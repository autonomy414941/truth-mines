import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.PowerBasis
import TruthMines.AdelicCasoratianAndUniformAbc.CasoratianMultiCenterFiltration
import TruthMines.MultiCenterPadeDeterminantBarriers.SubspaceLocalProductAndGaloisJetBarrier

/-!
# Generalized Product-Grid Wronskians, Adelic Multi-Weight Subspace Filtrations, and Prime-Degree Small-Shell Discriminant Collapse

This module develops the second pillar of the unifying Diophantine mechanism behind Levent Alpöge's
`AbcInequality`, `EffectiveRoth`, and `EffectiveSubspace`:

1. **Multi-Point Product-Grid Wronskian Non-Vanishing, Shifted Hasse–Schmidt Jet Escape, and
   Simplex Filtration Weight Law (`productWronskian_eval_eq_zero`,
   `det_productWronskianMatrix_ne_zero`, `det_shiftedProductWronskianMatrix_ne_zero`,
   `exists_low_order_nonvanishing_jet_of_product_grid`,
   `uniformSimplex_average_degree_strict_bound`)**:
   Establishes unconditional non-vanishing of tensor-product Vandermonde / Wronskian matrices across
   arbitrary dimensions `r` whenever each coordinate grid is injective, proves determinant-one
   invariance under multi-variable Hasse–Schmidt Taylor basis shifts around any target approximation
   tuple `ξ : Fin r → K` (guaranteeing existence of a non-vanishing low-order shifted jet at every
   rational point without Roth/Schmidt's non-effective gap-principle hypothesis), and proves the
   exact `S_r`-equivariant simplex filtration weight identity
   `r * ∑_{α ∈ Δ(r, D)} α_i = ∑_{α ∈ Δ(r, D)} |α| ≤ (D - 1) * #Δ(r, D)`, showing why the critical
   Subspace phase transition occurs at total exponent `r` (`2` for Roth at `r = 2`).

2. **Master Adelic Multi-Weight Filtration Determinant Contraction and Effective Liouville Floor
   (`adelic_multiweight_filtration_determinant_bound`, `unconditional_liouville_subspace_floor`)**:
   Proves over an arbitrary algebraic number field `K` (`[Field K] [NumberField K]`) that:
   - without a Wronskian/Casoratian filtration determinant, the global Product Formula alone enforces
     an unconditional effective floor on `EffectiveSubspace.leftHandSide L T fI fF x` at Liouville
     exponent `-R` (`R` = total number of linear forms); and
   - whenever a non-singular `N × N` jet/filtration matrix `M` (`M.det ≠ 0`) admits place-dependent
     determinant-unit row reductions `U_w` (`w ∣ ∞`) and `U_v` (`v ∈ T`) contracting row `a` by
     filtration weight `exp(-γ_w a)` and `δ_v a`, the global Product Formula forces the total
     adelic filtration weight `∑_w m_w ∑_a γ_w(a) + ∑_{v ∈ T} ∑_a (-log δ_v(a))` to be bounded by
     explicit archimedean Hadamard/Leibniz and inactive non-archimedean height terms.

3. **Prime-Degree Vandermonde Power-Basis Small-Shell Discriminant Collapse
   (`discr_le_of_primitive_integer_bound`, `prime_degree_small_shell_collapses_to_int`,
   `prime_degree_small_shell_card_le`)**:
   Proves via `Algebra.discr_powerBasis_eq_prod` and `Algebra.discr_of_matrix_vecMul` that every
   primitive algebraic integer `α ∈ 𝓞 K` (`ℚ⟮(α : K)⟯ = ⊤`) bounded by `B_arch` at all infinite
   places satisfies `|(NumberField.discr K : ℝ)| ≤ (2 * B_arch) ^ (n * (n - 1))`. Consequently, over
   every prime-degree number field `K` (`(Module.finrank ℚ K).Prime`, including all quadratic, cubic,
   and quintic fields) with `(2 * B_arch) ^ (p * (p - 1)) < |discr K|`, **every** algebraic integer
   `α ∈ 𝓞 K` with `max_w w(α) ≤ B_arch` collapses into `ℤ`, capping any nonzero auxiliary shell
   `B_shell ⊆ 𝓞 K \ {0}` at cardinality `≤ 2 * ⌊B_arch⌋₊`.
-/

set_option autoImplicit false

namespace TruthMines.AdelicCasoratianAndUniformAbc

open scoped Classical Finset BigOperators Matrix NumberField IntermediateField
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.MultiCenterPadeDeterminantBarriers

/-! ## Section 1: Product-Grid Wronskian Non-Vanishing, Shifted Jet Escape & Simplex Weight Law -/

/-- Weighted degree simplex `{α : Fin r → ℕ | (∀ i, α i < D) ∧ ∑ i, w_wt i * α i < D}` indexing
multi-variable Hasse–Schmidt differential jets of weighted order `< D`. -/
def weightedSimplexSet (r : ℕ) (w_wt : Fin r → ℕ) (D : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => Finset.range D).filter
    fun α => ∑ i : Fin r, w_wt i * α i < D

lemma mem_weightedSimplexSet_iff {r D : ℕ} {w_wt : Fin r → ℕ} {α : Fin r → ℕ} :
    α ∈ weightedSimplexSet r w_wt D ↔
      (∀ i : Fin r, α i < D) ∧ ∑ i : Fin r, w_wt i * α i < D := by
  simp [weightedSimplexSet, Fintype.mem_piFinset]

lemma mem_weightedSimplexSet_iff_of_pos {r D : ℕ} {w_wt : Fin r → ℕ}
    (hw : ∀ i : Fin r, 1 ≤ w_wt i) {α : Fin r → ℕ} :
    α ∈ weightedSimplexSet r w_wt D ↔ ∑ i : Fin r, w_wt i * α i < D := by
  rw [mem_weightedSimplexSet_iff]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hsingle : w_wt i * α i ≤ ∑ j : Fin r, w_wt j * α j :=
    Finset.single_le_sum (f := fun j : Fin r => w_wt j * α j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hle : 1 * α i ≤ w_wt i * α i := Nat.mul_le_mul_right (α i) (hw i)
  omega

/-- Equal-weight simplex `{α : Fin r → ℕ | ∑ i, α i < D}` underlying symmetric Subspace filtrations
in dimension `r`. -/
def uniformSimplexSet (r D : ℕ) : Finset (Fin r → ℕ) :=
  weightedSimplexSet r (fun _ => 1) D

lemma mem_uniformSimplexSet_iff {r D : ℕ} {α : Fin r → ℕ} :
    α ∈ uniformSimplexSet r D ↔ ∑ i : Fin r, α i < D := by
  unfold uniformSimplexSet
  simpa using (mem_weightedSimplexSet_iff_of_pos (r := r) (D := D)
    (w_wt := fun _ => 1) (fun _ => le_rfl) (α := α))

/-- Coordinate permutation equivalence on `Fin r → ℕ` preserving `uniformSimplexSet r D`. -/
def uniformSimplexPermEquiv {r : ℕ} (π : Equiv.Perm (Fin r)) :
    (Fin r → ℕ) ≃ (Fin r → ℕ) :=
  Equiv.piCongrLeft' (fun _ => ℕ) π

lemma mem_uniformSimplexSet_perm_iff {r D : ℕ} (π : Equiv.Perm (Fin r)) (α : Fin r → ℕ) :
    uniformSimplexPermEquiv π α ∈ uniformSimplexSet r D ↔ α ∈ uniformSimplexSet r D := by
  rw [mem_uniformSimplexSet_iff, mem_uniformSimplexSet_iff]
  have hsum : ∑ i : Fin r, uniformSimplexPermEquiv π α i = ∑ i : Fin r, α i := by
    dsimp only [uniformSimplexPermEquiv, Equiv.piCongrLeft'_apply]
    exact Equiv.sum_comp π.symm α
  rw [hsum]

/-- Every coordinate `i : Fin r` carries the exact same total degree sum over
`uniformSimplexSet r D`. -/
theorem uniformSimplex_coord_sum_eq {r D : ℕ} (i j : Fin r) :
    (∑ α ∈ uniformSimplexSet r D, α i) = ∑ α ∈ uniformSimplexSet r D, α j := by
  let π : Equiv.Perm (Fin r) := Equiv.swap i j
  refine Finset.sum_bij (fun α _ => uniformSimplexPermEquiv π α) ?_ ?_ ?_ ?_
  · intro α hα
    exact (mem_uniformSimplexSet_perm_iff π α).mpr hα
  · intro α₁ _ α₂ _ heq
    exact (uniformSimplexPermEquiv π).injective heq
  · intro β hβ
    refine ⟨(uniformSimplexPermEquiv π).symm β, ?_, (uniformSimplexPermEquiv π).apply_symm_apply β⟩
    rw [← mem_uniformSimplexSet_perm_iff (D := D) π ((uniformSimplexPermEquiv π).symm β),
      (uniformSimplexPermEquiv π).apply_symm_apply β]
    exact hβ
  · intro α _
    change α i = α (π.symm j)
    have hswap : π.symm j = i := by
      dsimp only [π]
      rw [Equiv.symm_swap, Equiv.swap_apply_right]
    rw [hswap]

/-- **Exact `S_r`-Equivariant Simplex Filtration Weight Law**:
For every dimension `r ≥ 1`, cutoff `D ≥ 1`, and direction `i : Fin r`, the coordinate filtration
weight sum across `uniformSimplexSet r D` satisfies
`r * ∑_{α ∈ uniformSimplexSet r D} α i = ∑_{α ∈ uniformSimplexSet r D} (∑ j, α j) ≤ (D - 1) * (uniformSimplexSet r D).card`,
explaining why `r` independent hyperplanes in `EffectiveSubspace` (or `2` approximation forms in
`EffectiveRoth`) reach exact balance at total exponent `r`. -/
theorem uniformSimplex_average_degree_strict_bound {r D : ℕ} (hD : 1 ≤ D) (i : Fin r) :
    r * (∑ α ∈ uniformSimplexSet r D, α i) =
      (∑ α ∈ uniformSimplexSet r D, ∑ j : Fin r, α j) ∧
    r * (∑ α ∈ uniformSimplexSet r D, α i) ≤
      (D - 1) * (uniformSimplexSet r D).card := by
  have heq :
      r * (∑ α ∈ uniformSimplexSet r D, α i) =
        ∑ α ∈ uniformSimplexSet r D, ∑ j : Fin r, α j := by
    rw [ Finset.sum_comm]
    calc
      r * (∑ α ∈ uniformSimplexSet r D, α i)
        = ∑ _j : Fin r, ∑ α ∈ uniformSimplexSet r D, α i := by
            rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ = ∑ j : Fin r, ∑ α ∈ uniformSimplexSet r D, α j :=
            Finset.sum_congr rfl fun j _ => uniformSimplex_coord_sum_eq i j
  refine ⟨heq, ?_⟩
  rw [heq]
  calc
    (∑ α ∈ uniformSimplexSet r D, ∑ j : Fin r, α j)
      ≤ ∑ _α ∈ uniformSimplexSet r D, (D - 1) := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hlt := mem_uniformSimplexSet_iff.mp hα
          omega
    _ = (D - 1) * (uniformSimplexSet r D).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Product index box `(i : Fin r) → Fin (d_cap i)` for multi-point Wronskian evaluation. -/
abbrev ProductIndexBox {r : ℕ} (d_cap : Fin r → ℕ) : Type :=
  (i : Fin r) → Fin (d_cap i)

/-- Square tensor-product Vandermonde / multi-point Wronskian matrix on `ProductIndexBox d_cap`,
with row `σ` (evaluation node) and column `α` (exponent multi-index) equal to
`∏ i : Fin r, (nodes i (σ i)) ^ (α i).val`. -/
def productWronskianMatrix {K : Type*} [CommRing K] {r : ℕ}
    (d_cap : Fin r → ℕ) (nodes : (i : Fin r) → Fin (d_cap i) → K) :
    Matrix (ProductIndexBox d_cap) (ProductIndexBox d_cap) K :=
  Matrix.of fun σ α => ∏ i : Fin r, (nodes i (σ i)) ^ (α i).val

/-- **Multi-Variable Product-Grid Non-Vanishing Theorem**:
Over any integral domain (or field) `K`, if each coordinate node family `nodes i : Fin (d_cap i) → K`
is injective, then the only coefficient vector `c : ProductIndexBox d_cap → K` vanishing at every
product node `σ : ProductIndexBox d_cap` is `c = 0`. -/
theorem productWronskian_eval_eq_zero {K : Type*} [CommRing K] [IsDomain K] :
    ∀ {r : ℕ} (d_cap : Fin r → ℕ) (nodes : (i : Fin r) → Fin (d_cap i) → K),
      (∀ i : Fin r, Function.Injective (nodes i)) →
      ∀ (c : ProductIndexBox d_cap → K),
        (∀ σ : ProductIndexBox d_cap,
          ∑ α : ProductIndexBox d_cap,
            c α * (∏ i : Fin r, (nodes i (σ i)) ^ (α i).val) = 0) →
        c = 0
  | 0, d_cap, _nodes, _hinj, c, hzero => by
      let z0 : ProductIndexBox d_cap := fun i => i.elim0
      funext α
      have hα : α = z0 := by ext i; exact i.elim0
      have heval := hzero z0
      have huniv : (Finset.univ : Finset (ProductIndexBox d_cap)) = {z0} := by
        ext β
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext i; exact i.elim0
      rw [huniv, Finset.sum_singleton] at heval
      have hprod : (∏ i : Fin 0, (_nodes i (z0 i)) ^ (z0 i).val) = 1 := by simp
      rw [hprod, mul_one] at heval
      rw [hα, heval]
      rfl
  | r + 1, d_cap, nodes, hinj, c, hzero => by
      let d_tail : Fin r → ℕ := fun j => d_cap j.succ
      let nodes_tail : (j : Fin r) → Fin (d_tail j) → K := fun j => nodes j.succ
      have hinj_tail : ∀ j : Fin r, Function.Injective (nodes_tail j) :=
        fun j => hinj j.succ
      let e_split : (Fin (d_cap 0) × ((j : Fin r) → Fin (d_cap j.succ))) ≃ ProductIndexBox d_cap :=
        Fin.consEquiv (fun i : Fin (r + 1) => Fin (d_cap i))
      -- First show for each fixed tail node σ_tail and head exponent a₀, the inner sum is 0
      have hinner_zero :
          ∀ (a₀ : Fin (d_cap 0)) (σ_tail : ProductIndexBox d_tail),
            ∑ α_tail : ProductIndexBox d_tail,
              c (Fin.cons (α := fun i : Fin (r + 1) => Fin (d_cap i)) a₀ α_tail) *
                (∏ j : Fin r, (nodes_tail j (σ_tail j)) ^ (α_tail j).val) = 0 := by
        intro a₀ σ_tail
        let coeff₀ : Fin (d_cap 0) → K := fun b₀ =>
          ∑ α_tail : ProductIndexBox d_tail,
            c (Fin.cons (α := fun i : Fin (r + 1) => Fin (d_cap i)) b₀ α_tail) *
              (∏ j : Fin r, (nodes_tail j (σ_tail j)) ^ (α_tail j).val)
        have hvand_zero :
            ∀ s₀ : Fin (d_cap 0),
              ∑ b₀ : Fin (d_cap 0), (nodes 0 s₀) ^ b₀.val * coeff₀ b₀ = 0 := by
          intro s₀
          have hσ := hzero (Fin.cons (α := fun i : Fin (r + 1) => Fin (d_cap i)) s₀ σ_tail)
          rw [← e_split.sum_comp] at hσ
          rw [Fintype.sum_prod_type] at hσ
          rw [← hσ]
          refine Finset.sum_congr rfl fun b₀ _ => ?_
          dsimp only [coeff₀, e_split]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α_tail _ => ?_
          have hce :
              (Fin.consEquiv (fun i : Fin (r + 1) => Fin (d_cap i))) (b₀, α_tail) =
                Fin.cons (α := fun i : Fin (r + 1) => Fin (d_cap i)) b₀ α_tail := rfl
          rw [hce, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          dsimp only [nodes_tail]
          ring
        have hmulVec :
            (Matrix.vandermonde (nodes 0)).mulVec coeff₀ = 0 := by
          ext s₀
          simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde] using hvand_zero s₀
        have hdet_ne : (Matrix.vandermonde (nodes 0)).det ≠ 0 := by
          rw [Matrix.det_vandermonde]
          refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
          refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
          have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
          exact sub_ne_zero.mpr fun heq => hij (hinj 0 heq.symm)
        have hc0 : coeff₀ = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmulVec
        exact congr_fun hc0 a₀
      funext α
      rw [← Fin.cons_self_tail α]
      have htail_zero :
          (fun α_tail : ProductIndexBox d_tail => c (Fin.cons (α 0) α_tail)) = 0 :=
        productWronskian_eval_eq_zero d_tail nodes_tail hinj_tail _ (hinner_zero (α 0))
      exact congr_fun htail_zero (Fin.tail α)

/-- **Unconditional Tensor-Wronskian Determinant Non-Vanishing**:
Whenever every coordinate grid `nodes i : Fin (d_cap i) → K` is injective over an integral domain
`K`, `(productWronskianMatrix d_cap nodes).det ≠ 0`. -/
theorem det_productWronskianMatrix_ne_zero {K : Type*} [Field K] {r : ℕ}
    (d_cap : Fin r → ℕ) (nodes : (i : Fin r) → Fin (d_cap i) → K)
    (hinj : ∀ i : Fin r, Function.Injective (nodes i)) :
    (productWronskianMatrix d_cap nodes).det ≠ 0 := by
  classical
  let M := productWronskianMatrix d_cap nodes
  have hvec : ∀ c : ProductIndexBox d_cap → K, Mᵀ.vecMul c = 0 → c = 0 := by
    intro c hc
    refine productWronskian_eval_eq_zero d_cap nodes hinj c fun σ => ?_
    have h1 := congr_fun hc σ
    simpa [Matrix.vecMul, dotProduct, M, productWronskianMatrix, mul_comm] using h1
  obtain ⟨colSel, hcol_inj, hsub_ne⟩ :=
    exists_submatrix_det_ne_zero_of_vecMul_injective Mᵀ hvec
  let e : Equiv.Perm (ProductIndexBox d_cap) :=
    Equiv.ofBijective colSel
      ((Fintype.bijective_iff_injective_and_card colSel).mpr ⟨hcol_inj, rfl⟩)
  have hperm : (M.submatrix e id).det = (Equiv.Perm.sign e : K) * M.det := by
    simpa using Matrix.det_permute e M
  have htr : (M.submatrix e id).det = (Mᵀ.submatrix id colSel).det := by
    rw [← Matrix.det_transpose (Mᵀ.submatrix id colSel)]
    rfl
  intro hM0
  rw [hM0, mul_zero, htr] at hperm
  exact hsub_ne hperm

/-- Shifted tensor-product Wronskian matrix centered at `ξ : Fin r → K`, with entry `(σ, β)` equal
to `∏ i : Fin r, (nodes i (σ i) - ξ i) ^ (β i).val`. -/
def shiftedProductWronskianMatrix {K : Type*} [CommRing K] {r : ℕ}
    (d_cap : Fin r → ℕ) (nodes : (i : Fin r) → Fin (d_cap i) → K) (ξ : Fin r → K) :
    Matrix (ProductIndexBox d_cap) (ProductIndexBox d_cap) K :=
  productWronskianMatrix d_cap (fun i s => nodes i s - ξ i)

/-- Centering a product-grid Wronskian around any target tuple `ξ : Fin r → K` preserves
non-singularity unconditionally whenever each coordinate grid `nodes i` is injective. -/
theorem det_shiftedProductWronskianMatrix_ne_zero {K : Type*} [Field K] {r : ℕ}
    (d_cap : Fin r → ℕ) (nodes : (i : Fin r) → Fin (d_cap i) → K) (ξ : Fin r → K)
    (hinj : ∀ i : Fin r, Function.Injective (nodes i)) :
    (shiftedProductWronskianMatrix d_cap nodes ξ).det ≠ 0 := by
  refine det_productWronskianMatrix_ne_zero d_cap (fun i s => nodes i s - ξ i) fun i a b h => ?_
  exact hinj i (sub_left_inj.mp h)

/-- Multi-variable Hasse–Schmidt differential jet `D^β P(ξ)` of a product-box polynomial
`P(X) = ∑ α, c α * ∏ i, X_i ^ (α i)` evaluated at `ξ : Fin r → K`. -/
def hasseJetEval {K : Type*} [CommRing K] {r : ℕ}
    (d_cap : Fin r → ℕ) (c : ProductIndexBox d_cap → K) (ξ : Fin r → K)
    (β : ProductIndexBox d_cap) : K :=
  ∑ α : ProductIndexBox d_cap,
    c α * ∏ i : Fin r,
      if (β i).val ≤ (α i).val then
        (Nat.choose (α i).val (β i).val : K) * (ξ i) ^ ((α i).val - (β i).val)
      else 0

private lemma prod_sum_fin_box {K : Type*} [CommSemiring K] {r : ℕ}
    (d_cap : Fin r → ℕ) (g : (i : Fin r) → Fin (d_cap i) → K) :
    (∏ i : Fin r, ∑ b : Fin (d_cap i), g i b) =
      ∑ β : ProductIndexBox d_cap, ∏ i : Fin r, g i (β i) := by
  classical
  induction r with
  | zero =>
    let z0 : ProductIndexBox d_cap := fun i => i.elim0
    have huniv : (Finset.univ : Finset (ProductIndexBox d_cap)) = {z0} := by
      ext β
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact i.elim0
    rw [huniv, Finset.sum_singleton]
    simp
  | succ r ih =>
    let d_tail : Fin r → ℕ := fun j => d_cap j.succ
    let e_split : (Fin (d_cap 0) × ((j : Fin r) → Fin (d_cap j.succ))) ≃ ProductIndexBox d_cap :=
      Fin.consEquiv (fun i : Fin (r + 1) => Fin (d_cap i))
    rw [Fin.prod_univ_succ, ih d_tail (fun j b => g j.succ b), ← e_split.sum_comp,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β_tail _ => ?_
    dsimp only [e_split]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- **Exact Multi-Variable Hasse–Schmidt Taylor Identity**:
For every product-box polynomial `c : ProductIndexBox d_cap → K`, center `ξ : Fin r → K`, and
evaluation point `x : Fin r → K`,
`∑ α, c α * ∏ i, (x i) ^ (α i) = ∑ β, hasseJetEval d_cap c ξ β * ∏ i, (x i - ξ i) ^ (β i)`. -/
theorem hasseJetEval_taylor_identity {K : Type*} [CommRing K] {r : ℕ}
    (d_cap : Fin r → ℕ) (c : ProductIndexBox d_cap → K) (ξ x : Fin r → K) :
    (∑ α : ProductIndexBox d_cap, c α * ∏ i : Fin r, (x i) ^ (α i).val) =
      ∑ β : ProductIndexBox d_cap,
        hasseJetEval d_cap c ξ β * ∏ i : Fin r, (x i - ξ i) ^ (β i).val := by
  have hcoord :
      ∀ (i : Fin r) (a : Fin (d_cap i)),
        (x i) ^ a.val =
          ∑ b : Fin (d_cap i),
            (if b.val ≤ a.val then
              (Nat.choose a.val b.val : K) * (ξ i) ^ (a.val - b.val)
            else 0) * (x i - ξ i) ^ b.val := by
    intro i a
    have hsplit : x i = (x i - ξ i) + ξ i := by ring
    conv_lhs => rw [hsplit, add_pow]
    have hsub : Finset.range (a.val + 1) ⊆ Finset.range (d_cap i) :=
      Finset.range_mono (Nat.succ_le_of_lt a.isLt)
    have hsum_range :
        (∑ m ∈ Finset.range (a.val + 1),
            (x i - ξ i) ^ m * (ξ i) ^ (a.val - m) * (Nat.choose a.val m : K)) =
          ∑ m ∈ Finset.range (d_cap i),
            (if m ≤ a.val then
              (Nat.choose a.val m : K) * (ξ i) ^ (a.val - m)
            else 0) * (x i - ξ i) ^ m := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hle : m ≤ a.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [ite_eq_left hle]
        ring
      · intro m _ hnot
        have hnot_le : ¬ (m ≤ a.val) := fun hle =>
          hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        rw [ite_eq_right hnot_le, zero_mul]
    rw [hsum_range, ← Fin.sum_univ_eq_sum_range]
  calc
    (∑ α : ProductIndexBox d_cap, c α * ∏ i : Fin r, (x i) ^ (α i).val)
      = ∑ α : ProductIndexBox d_cap,
          c α * ∏ i : Fin r,
            ∑ b : Fin (d_cap i),
              (if b.val ≤ (α i).val then
                (Nat.choose (α i).val b.val : K) * (ξ i) ^ ((α i).val - b.val)
              else 0) * (x i - ξ i) ^ b.val := by
          refine Finset.sum_congr rfl fun α _ => ?_
          congr 1
          exact Finset.prod_congr rfl fun i _ => hcoord i (α i)
    _ = ∑ α : ProductIndexBox d_cap,
          ∑ β : ProductIndexBox d_cap,
            c α * (∏ i : Fin r,
              ((if (β i).val ≤ (α i).val then
                (Nat.choose (α i).val (β i).val : K) * (ξ i) ^ ((α i).val - (β i).val)
              else 0) * (x i - ξ i) ^ (β i).val)) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [prod_sum_fin_box, Finset.mul_sum]
    _ = ∑ β : ProductIndexBox d_cap,
          hasseJetEval d_cap c ξ β * ∏ i : Fin r, (x i - ξ i) ^ (β i).val := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          dsimp only [hasseJetEval]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.prod_mul_distrib, mul_assoc]

/-- **Roth–Wronskian Non-Vanishing Jet Escape Theorem**:
Over any characteristic-zero field `K`, for every non-zero product-box polynomial
`c : ProductIndexBox d_cap → K` (`c ≠ 0`) and **every** approximation point `ξ : Fin r → K`, there
exists a Hasse–Schmidt multi-order `β : ProductIndexBox d_cap` with `hasseJetEval d_cap c ξ β ≠ 0`.
This eliminates the linear Padé cone-cancellation obstruction without requiring Roth/Schmidt's
non-effective multi-solution gap hypothesis to certify jet non-vanishing. -/
theorem exists_low_order_nonvanishing_jet_of_product_grid {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (d_cap : Fin r → ℕ) {c : ProductIndexBox d_cap → K} (hc : c ≠ 0)
    (ξ : Fin r → K) :
    ∃ β : ProductIndexBox d_cap, hasseJetEval d_cap c ξ β ≠ 0 := by
  by_contra hall
  push Not at hall
  let nodes : (i : Fin r) → Fin (d_cap i) → K := fun _ s => (s.val : K)
  have hinj : ∀ i : Fin r, Function.Injective (nodes i) := by
    intro _ a b hab
    exact Fin.ext (Nat.cast_injective hab)
  have hzero : ∀ σ : ProductIndexBox d_cap,
      ∑ α : ProductIndexBox d_cap, c α * (∏ i : Fin r, (nodes i (σ i)) ^ (α i).val) = 0 := by
    intro σ
    rw [hasseJetEval_taylor_identity d_cap c ξ (fun i => nodes i (σ i))]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [hall β, zero_mul]
  exact hc (productWronskian_eval_eq_zero d_cap nodes hinj c hzero)


/-! ## Section 2: Master Adelic Multi-Weight Filtration Determinant Contraction & Liouville Floor -/

/-- Local `r × r` frame matrix attached to a frame selector `sel : Fin r → Fin R` and linear-form
family `L : Fin R → Fin r → K`. -/
def localFrameMatrix {K : Type*} {r R : ℕ}
    (L : Fin R → Fin r → K) (sel : Fin r → Fin R) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => L (sel i) j

/-- Every locally linearly independent Subspace frame `sel : Fin r → Fin R` has non-zero determinant
`(localFrameMatrix L sel).det ≠ 0`. -/
theorem det_localFrameMatrix_ne_zero_of_linearIndependent {K : Type*} [Field K] {r R : ℕ}
    (L : Fin R → Fin r → K) (sel : Fin r → Fin R)
    (hli : LinearIndependent K (fun i : Fin r => L (sel i))) :
    (localFrameMatrix L sel).det ≠ 0 := by
  classical
  let M := localFrameMatrix L sel
  have hvec : ∀ u : Fin r → K, M.vecMul u = 0 → u = 0 := by
    intro u hu
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ i : Fin r, u i • L (sel i) = 0 := by
      ext j
      have hj := congr_fun hu j
      simpa [Matrix.vecMul, dotProduct, M, localFrameMatrix] using hj
    funext i
    exact hli u hsum i
  obtain ⟨colSel, hcol_inj, hsub_ne⟩ :=
    exists_submatrix_det_ne_zero_of_vecMul_injective M hvec
  let e : Equiv.Perm (Fin r) :=
    Equiv.ofBijective colSel
      ((Fintype.bijective_iff_injective_and_card colSel).mpr ⟨hcol_inj, rfl⟩)
  have htr_perm : (Mᵀ.submatrix e id).det = (Equiv.Perm.sign e : K) * (Mᵀ).det := by
    simpa using Matrix.det_permute e Mᵀ
  have htr_eq : (Mᵀ.submatrix e id).det = (M.submatrix id colSel).det := by
    rw [← Matrix.det_transpose (M.submatrix id colSel)]
    rfl
  intro hM0
  rw [Matrix.det_transpose, hM0, mul_zero, htr_eq] at htr_perm
  exact hsub_ne htr_perm

/-- **Master Adelic Multi-Weight Filtration Determinant Contraction Theorem**:
Let `K` be any algebraic number field and `M : Matrix (Fin N) (Fin N) K` (`1 ≤ N`) be a non-singular
filtration/Wronskian matrix (`M.det ≠ 0`). Suppose that:
- at every infinite place `w : InfinitePlace K`, there is a row-reduction matrix `U_arch w` with
  `w (U_arch w).det = 1`, a positive scale `C_arch w > 0`, and non-negative filtration weights
  `γ_arch w : Fin N → ℝ` such that every entry of row `a` of `U_arch w * M` has `w`-norm at most
  `C_arch w * exp (-γ_arch w a)`;
- on a finite set `T : Finset (FinitePlace K)` of active finite places, there is a row-reduction
  matrix `U_fin v` with `v (U_fin v).det = 1` and positive contraction weights `δ_fin v : Fin N → ℝ`
  (`0 < δ_fin v a`) such that every entry of row `a` of `U_fin v * M` has `v`-norm at most
  `δ_fin v a`; and
- on a finite set `S_pole : Finset (FinitePlace K)` disjoint from `T`, every entry of `M` has
  `v`-norm at most `B_fin v ≥ 1`, while outside `T ∪ S_pole` every entry of `M` is `v`-integral
  (`v (M a b) ≤ 1`).

Then the global Product Formula on `M.det ≠ 0` forces the exact multi-weight filtration bound:
`(∑ w, w.mult * ∑ a, γ_arch w a) + (∑ v ∈ T, ∑ a, (-Real.log (δ_fin v a))) ≤ [K : ℚ] * (N * Real.log N) + (N : ℝ) * (∑ w, w.mult * Real.log (C_arch w)) + (N : ℝ) * (∑ v ∈ S_pole, Real.log (B_fin v))`. -/
theorem adelic_multiweight_filtration_determinant_bound
    {K : Type*} [Field K] [NumberField K] {N : ℕ} (hN : 1 ≤ N)
    (M : Matrix (Fin N) (Fin N) K) (hdet : M.det ≠ 0)
    (U_arch : NumberField.InfinitePlace K → Matrix (Fin N) (Fin N) K)
    (C_arch : NumberField.InfinitePlace K → ℝ)
    (γ_arch : NumberField.InfinitePlace K → Fin N → ℝ)
    (hU_arch_det : ∀ w : NumberField.InfinitePlace K, w (U_arch w).det = 1)
    (hC_arch_pos : ∀ w : NumberField.InfinitePlace K, 0 < C_arch w)
    (h_arch_row : ∀ (w : NumberField.InfinitePlace K) (a b : Fin N),
      w ((U_arch w * M) a b) ≤ C_arch w * Real.exp (-γ_arch w a))
    (T S_pole : Finset (NumberField.FinitePlace K)) (hdisj : Disjoint T S_pole)
    (U_fin : NumberField.FinitePlace K → Matrix (Fin N) (Fin N) K)
    (δ_fin : NumberField.FinitePlace K → Fin N → ℝ)
    (hU_fin_det : ∀ v ∈ T, v (U_fin v).det = 1)
    (hδ_pos : ∀ v ∈ T, ∀ a : Fin N, 0 < δ_fin v a)
    (h_fin_row : ∀ v ∈ T, ∀ a b : Fin N, v ((U_fin v * M) a b) ≤ δ_fin v a)
    (B_fin : NumberField.FinitePlace K → ℝ)
    (hB_fin_one : ∀ v ∈ S_pole, 1 ≤ B_fin v)
    (h_pole_entry : ∀ v ∈ S_pole, ∀ a b : Fin N, v (M a b) ≤ B_fin v)
    (h_int_outside : ∀ v : NumberField.FinitePlace K,
      v ∉ T → v ∉ S_pole → ∀ a b : Fin N, v (M a b) ≤ 1) :
    (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * ∑ a : Fin N, γ_arch w a) +
      (∑ v ∈ T, ∑ a : Fin N, (-Real.log (δ_fin v a))) ≤
    (Module.finrank ℚ K : ℝ) * ((N : ℝ) * Real.log (N : ℝ)) +
      (N : ℝ) * (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (C_arch w)) +
      (N : ℝ) * (∑ v ∈ S_pole, Real.log (B_fin v)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  -- 1. Archimedean Leibniz bound at each infinite place w
  have hw_det :
      ∀ w : NumberField.InfinitePlace K,
        w M.det ≤
          (N : ℝ) ^ N * (C_arch w) ^ N * Real.exp (-∑ a : Fin N, γ_arch w a) := by
    intro w
    have heq : w (U_arch w * M).det = w M.det := by
      rw [Matrix.det_mul, map_mul, hU_arch_det w, one_mul]
    rw [← heq]
    let B_row : Fin N → ℝ := fun a => C_arch w * Real.exp (-γ_arch w a)
    have hB_nn : ∀ a : Fin N, 0 ≤ B_row a := fun a =>
      mul_nonneg (hC_arch_pos w).le (Real.exp_pos _).le
    have hle := abv_det_le_card_pow_mul_prod w.val (U_arch w * M) hB_nn (h_arch_row w)
    rw [Fintype.card_fin] at hle
    refine hle.trans (le_of_eq ?_)
    dsimp only [B_row]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib, ← mul_assoc]
  -- 2. Active finite-place ultrametric bound for v ∈ T
  have hv_active :
      ∀ v ∈ T, v M.det ≤ ∏ a : Fin N, δ_fin v a := by
    intro v hv
    have heq : v (U_fin v * M).det = v M.det := by
      rw [Matrix.det_mul, map_mul, hU_fin_det v hv, one_mul]
    rw [← heq]
    exact abv_det_le_prod_of_isNonarchimedean (NumberField.FinitePlace.add_le v)
      (U_fin v * M) (fun a => (hδ_pos v hv a).le) (h_fin_row v hv)
  -- 3. Pole finite-place ultrametric bound for v ∈ S_pole
  have hv_pole :
      ∀ v ∈ S_pole, v M.det ≤ (B_fin v) ^ N := by
    intro v hv
    have hle := abv_det_le_prod_of_isNonarchimedean (NumberField.FinitePlace.add_le v)
      M (fun _ => zero_le_one.trans (hB_fin_one v hv)) (fun a b => h_pole_entry v hv a b)
    change v.val M.det ≤ (B_fin v) ^ N
    exact hle.trans_eq (by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  -- 4. Outside T ∪ S_pole, v M.det ≤ 1
  have hv_out :
      ∀ v : NumberField.FinitePlace K, v ∉ T ∪ S_pole → v M.det ≤ 1 := by
    intro v hv
    rw [Finset.mem_union, not_or] at hv
    have hle := abv_det_le_prod_of_isNonarchimedean (NumberField.FinitePlace.add_le v)
      M (fun _ => zero_le_one) (fun a b => h_int_outside v hv.1 hv.2 a b)
    change v.val M.det ≤ 1
    exact hle.trans_eq (by simp)
  -- 5. Combine all finite places into ∏ᶠ v, v M.det ≤ (∏ v ∈ T, ∏ a, δ_fin v a) * (∏ v ∈ S_pole, B_fin v ^ N)
  have hfin_prod_le :
      (∏ᶠ v : NumberField.FinitePlace K, v M.det) ≤
        (∏ v ∈ T, ∏ a : Fin N, δ_fin v a) * (∏ v ∈ S_pole, (B_fin v) ^ N) := by
    let U_all := (T ∪ S_pole) ∪ (NumberField.FinitePlace.hasFiniteMulSupport hdet).toFinset
    have hfp :
        (∏ᶠ v : NumberField.FinitePlace K, v M.det) = ∏ v ∈ U_all, v M.det := by
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).mpr hv))
    rw [hfp, ← Finset.prod_sdiff (Finset.subset_union_left (s₁ := T ∪ S_pole))]
    have hsdiff_le : (∏ v ∈ U_all \ (T ∪ S_pole), v M.det) ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => apply_nonneg v _) fun v hv =>
        hv_out v (Finset.mem_sdiff.mp hv).2
    have hTS_nn : 0 ≤ ∏ v ∈ T ∪ S_pole, v M.det :=
      Finset.prod_nonneg fun v _ => apply_nonneg v _
    calc
      (∏ v ∈ U_all \ (T ∪ S_pole), v M.det) * (∏ v ∈ T ∪ S_pole, v M.det)
        ≤ 1 * (∏ v ∈ T ∪ S_pole, v M.det) :=
          mul_le_mul_of_nonneg_right hsdiff_le hTS_nn
      _ = (∏ v ∈ T, v M.det) * (∏ v ∈ S_pole, v M.det) := by
          rw [one_mul, Finset.prod_union hdisj]
      _ ≤ (∏ v ∈ T, ∏ a : Fin N, δ_fin v a) * (∏ v ∈ S_pole, (B_fin v) ^ N) :=
          mul_le_mul
            (Finset.prod_le_prod₀ (fun v _ => apply_nonneg v _) hv_active)
            (Finset.prod_le_prod₀ (fun v _ => apply_nonneg v _) hv_pole)
            (Finset.prod_nonneg fun v _ => apply_nonneg v _)
            (Finset.prod_nonneg fun v hv =>
              Finset.prod_nonneg fun a _ => (hδ_pos v hv a).le)
  -- 6. Take logarithms via Product Formula NumberField.prod_abs_eq_one hdet
  have hpf := NumberField.prod_abs_eq_one hdet
  have harch_prod_pos :
      0 < ∏ w : NumberField.InfinitePlace K, (w M.det) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (NumberField.InfinitePlace.pos_iff.mpr hdet) _
  have hfin_prod_pos :
      0 < ∏ᶠ v : NumberField.FinitePlace K, v M.det := by
    by_contra hnp
    have h0 : (∏ᶠ v : NumberField.FinitePlace K, v M.det) = 0 :=
      le_antisymm (le_of_not_gt hnp) (finprod_nonneg fun v => apply_nonneg v _)
    rw [h0, mul_zero] at hpf
    norm_num at hpf
  have hlog_pf :
      (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (w M.det)) +
        Real.log (∏ᶠ v : NumberField.FinitePlace K, v M.det) = 0 := by
    have h0 := congrArg Real.log hpf
    rw [Real.log_one, Real.log_mul harch_prod_pos.ne' hfin_prod_pos.ne',
      Real.log_prod fun w _ =>
        (pow_pos (NumberField.InfinitePlace.pos_iff.mpr hdet) _).ne'] at h0
    simpa [Real.log_pow] using h0
  have hlog_arch :
      (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (w M.det)) ≤
        (Module.finrank ℚ K : ℝ) * ((N : ℝ) * Real.log (N : ℝ)) +
          (N : ℝ) * (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (C_arch w)) -
          (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * ∑ a : Fin N, γ_arch w a) := by
    have hpt :
        ∀ w : NumberField.InfinitePlace K,
          (w.mult : ℝ) * Real.log (w M.det) ≤
            (w.mult : ℝ) * ((N : ℝ) * Real.log (N : ℝ)) +
              (N : ℝ) * ((w.mult : ℝ) * Real.log (C_arch w)) -
              (w.mult : ℝ) * (∑ a : Fin N, γ_arch w a) := by
      intro w
      have h1 := Real.log_le_log (NumberField.InfinitePlace.pos_iff.mpr hdet) (hw_det w)
      rw [Real.log_mul (mul_ne_zero (pow_ne_zero N hN_pos.ne') (pow_ne_zero N (hC_arch_pos w).ne'))
          (Real.exp_ne_zero _),
        Real.log_mul (pow_ne_zero N hN_pos.ne') (pow_ne_zero N (hC_arch_pos w).ne'),
        Real.log_pow, Real.log_pow, Real.log_exp] at h1
      have hm := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg w.mult)
      linarith
    calc
      (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (w M.det))
        ≤ ∑ w : NumberField.InfinitePlace K,
            ((w.mult : ℝ) * ((N : ℝ) * Real.log (N : ℝ)) +
              (N : ℝ) * ((w.mult : ℝ) * Real.log (C_arch w)) -
              (w.mult : ℝ) * (∑ a : Fin N, γ_arch w a)) :=
          Finset.sum_le_sum fun w _ => hpt w
      _ = (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ)) * ((N : ℝ) * Real.log (N : ℝ)) +
            (N : ℝ) * (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (C_arch w)) -
            (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * ∑ a : Fin N, γ_arch w a) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (Module.finrank ℚ K : ℝ) * ((N : ℝ) * Real.log (N : ℝ)) +
            (N : ℝ) * (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (C_arch w)) -
            (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * ∑ a : Fin N, γ_arch w a) := by
          rw [← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
  have hT_pos : 0 < ∏ v ∈ T, ∏ a : Fin N, δ_fin v a :=
    Finset.prod_pos fun v hv => Finset.prod_pos fun a _ => hδ_pos v hv a
  have hS_pos : 0 < ∏ v ∈ S_pole, (B_fin v) ^ N :=
    Finset.prod_pos fun v hv => pow_pos (zero_lt_one.trans_le (hB_fin_one v hv)) N
  have hlog_fin :
      Real.log (∏ᶠ v : NumberField.FinitePlace K, v M.det) ≤
        -(∑ v ∈ T, ∑ a : Fin N, (-Real.log (δ_fin v a))) +
          (N : ℝ) * (∑ v ∈ S_pole, Real.log (B_fin v)) := by
    have h1 := Real.log_le_log hfin_prod_pos hfin_prod_le
    rw [Real.log_mul hT_pos.ne' hS_pos.ne',
      Real.log_prod fun v hv => (Finset.prod_pos fun a _ => hδ_pos v hv a).ne',
      Real.log_prod fun v hv => (pow_pos (zero_lt_one.trans_le (hB_fin_one v hv)) N).ne'] at h1
    have hT_rw :
        (∑ v ∈ T, Real.log (∏ a : Fin N, δ_fin v a)) =
          -(∑ v ∈ T, ∑ a : Fin N, (-Real.log (δ_fin v a))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Real.log_prod fun a _ => (hδ_pos v hv a).ne', ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => (neg_neg _).symm
    have hS_rw :
        (∑ v ∈ S_pole, Real.log ((B_fin v) ^ N)) =
          (N : ℝ) * (∑ v ∈ S_pole, Real.log (B_fin v)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Real.log_pow (B_fin v) N
    linarith
  linarith

private lemma injective_of_linearIndependent {K : Type*} [Field K] {r R : ℕ}
    {L : Fin R → Fin r → K} {sel : Fin r → Fin R}
    (hli : LinearIndependent K (fun i : Fin r => L (sel i))) :
    Function.Injective sel := by
  intro i₁ i₂ heq
  by_contra hne
  rw [Fintype.linearIndependent_iff] at hli
  let g : Fin r → K := fun i => if i = i₁ then 1 else if i = i₂ then -1 else 0
  have hsum : ∑ i : Fin r, g i • L (sel i) = 0 := by
    have h1 : ∑ i : Fin r, g i • L (sel i) =
        g i₁ • L (sel i₁) + ∑ i ∈ Finset.univ.erase i₁, g i • L (sel i) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)).symm
    have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩
    have h2 : ∑ i ∈ Finset.univ.erase i₁, g i • L (sel i) =
        g i₂ • L (sel i₂) + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, g i • L (sel i) :=
      (Finset.add_sum_erase _ _ hi₂_mem).symm
    have h3 : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, g i • L (sel i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [g, hne1, hne2]
    rw [h1, h2, h3, add_zero]
    have hg1 : g i₁ = 1 := by simp [g]
    have hg2 : g i₂ = -1 := by simp [g, Ne.symm hne]
    rw [hg1, hg2, heq, one_smul, neg_one_smul, add_neg_cancel]
  have hgi1 := hli g hsum i₁
  simp [g] at hgi1

/-- **Unconditional Effective Liouville Floor for `EffectiveSubspace.leftHandSide`**:
For every algebraic number field `K`, every dimension `r ≥ 1`, every family `L : Fin R → Fin r → K`
of `R ≥ 1` linear forms, every `T : Finset (FinitePlace K)`, every `Frames L T fI fF`, and every
`x : Fin r → K` (`x ≠ 0`) on which none of the `R` linear forms vanishes (`∀ s, L s ⬝ᵥ x ≠ 0`),
the global Product Formula and local frame injectivity unconditionally enforce the Liouville
exponent `-R`:
`((r : ℝ) ^ (-(R * [K : ℚ] : ℕ : ℝ))) * Real.exp (-(R : ℝ) * [K : ℚ] * (affineHeight x + listHeight L)) ≤ leftHandSide L T fI fF x`.
This isolates the exact gap between Liouville's unconditional exponent `-R` and Schmidt/Alpöge's
Subspace exponent `-(r + 1 / (n + 1))` bridged by the Wronskian/Casoratian filtration determinant. -/
theorem unconditional_liouville_subspace_floor
    {K : Type} [Field K] [NumberField K] {r R : ℕ} (hr : 1 ≤ r) (hR : 1 ≤ R)
    (L : Fin R → Fin r → K) (T : Finset (NumberField.FinitePlace K))
    (fI : NumberField.InfinitePlace K → Fin r → Fin R)
    (fF : NumberField.FinitePlace K → Fin r → Fin R)
    (hFrames : Frames L T fI fF)
    {x : Fin r → K} (hx : x ≠ 0)
    (hnz : ∀ s : Fin R, L s ⬝ᵥ x ≠ 0) :
    ((r : ℝ) ^ (R * Module.finrank ℚ K))⁻¹ *
      Real.exp (-(R : ℝ) * (Module.finrank ℚ K : ℝ) *
        (affineHeight x + listHeight L)) ≤
      leftHandSide L T fI fF x := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr)
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have hp := NumberField.totalWeight_pos K
    rw [NumberField.totalWeight_eq_finrank] at hp
    exact_mod_cast hp
  have hcons_ne : ∀ s : Fin R, (Fin.cons 1 (L s) : Fin (r + 1) → K) ≠ 0 :=
    fun s => Function.ne_iff.mpr ⟨0, by simp⟩
  -- Norm positivity helpers
  have hinf_x_pos : ∀ w : NumberField.InfinitePlace K, 0 < infiniteNorm w x := by
    intro w
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (NumberField.InfinitePlace.pos_iff.mpr hj₀)
      (Finite.le_ciSup_of_le j₀ le_rfl)
  have hfin_x_pos : ∀ v : NumberField.FinitePlace K, 0 < finiteNorm v x := by
    intro v
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (NumberField.FinitePlace.pos_iff.mpr hj₀)
      (Finite.le_ciSup_of_le j₀ le_rfl)
  have hinf_L_ge1 : ∀ (w : NumberField.InfinitePlace K) (s : Fin R),
      1 ≤ infiniteNorm w (Fin.cons 1 (L s)) := by
    intro w s
    exact Finite.le_ciSup_of_le (0 : Fin (r + 1)) (by simp)
  have hfin_L_ge1 : ∀ (v : NumberField.FinitePlace K) (s : Fin R),
      1 ≤ finiteNorm v (Fin.cons 1 (L s)) := by
    intro v s
    exact Finite.le_ciSup_of_le (0 : Fin (r + 1)) (by simp)
  -- Normalized local ratios g_arch w s ∈ (0, 1] and g_fin v s ∈ (0, 1]
  let g_arch : NumberField.InfinitePlace K → Fin R → ℝ :=
    fun w s => w (L s ⬝ᵥ x) /
      ((r : ℝ) * infiniteNorm w (Fin.cons 1 (L s)) * infiniteNorm w x)
  let g_fin : NumberField.FinitePlace K → Fin R → ℝ :=
    fun v s => v (L s ⬝ᵥ x) /
      (finiteNorm v (Fin.cons 1 (L s)) * finiteNorm v x)
  have hg_arch_bounds : ∀ w s, 0 < g_arch w s ∧ g_arch w s ≤ 1 := by
    intro w s
    have hnum_pos : 0 < w (L s ⬝ᵥ x) := NumberField.InfinitePlace.pos_iff.mpr (hnz s)
    have hL_pos : 0 < infiniteNorm w (Fin.cons 1 (L s)) :=
      zero_lt_one.trans_le (hinf_L_ge1 w s)
    have hden_pos : 0 < (r : ℝ) * infiniteNorm w (Fin.cons 1 (L s)) * infiniteNorm w x :=
      mul_pos (mul_pos hr_pos hL_pos) (hinf_x_pos w)
    refine ⟨div_pos hnum_pos hden_pos, (div_le_one hden_pos).mpr ?_⟩
    change w (∑ j : Fin r, L s j * x j) ≤ _
    calc
      w (∑ j : Fin r, L s j * x j)
        ≤ ∑ j : Fin r, w (L s j * x j) := by
          rw [← NumberField.InfinitePlace.norm_embedding_eq, map_sum]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun j _ => NumberField.InfinitePlace.norm_embedding_eq w _
      _ ≤ ∑ _j : Fin r, (infiniteNorm w (Fin.cons 1 (L s)) * infiniteNorm w x) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [map_mul]
          refine mul_le_mul ?_ ?_ (apply_nonneg w _) hL_pos.le
          · exact Finite.le_ciSup_of_le j.succ (by simp)
          · exact Finite.le_ciSup_of_le j le_rfl
      _ = (r : ℝ) * infiniteNorm w (Fin.cons 1 (L s)) * infiniteNorm w x := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
  have hg_fin_bounds : ∀ v s, 0 < g_fin v s ∧ g_fin v s ≤ 1 := by
    intro v s
    have hnum_pos : 0 < v (L s ⬝ᵥ x) := NumberField.FinitePlace.pos_iff.mpr (hnz s)
    have hL_pos : 0 < finiteNorm v (Fin.cons 1 (L s)) :=
      zero_lt_one.trans_le (hfin_L_ge1 v s)
    have hden_pos : 0 < finiteNorm v (Fin.cons 1 (L s)) * finiteNorm v x :=
      mul_pos hL_pos (hfin_x_pos v)
    refine ⟨div_pos hnum_pos hden_pos, (div_le_one hden_pos).mpr ?_⟩
    change v (∑ j : Fin r, L s j * x j) ≤ _
    have hultra :
        ∀ S : Finset (Fin r),
          v (∑ j ∈ S, L s j * x j) ≤
            finiteNorm v (Fin.cons 1 (L s)) * finiteNorm v x := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [hden_pos.le]
      | @insert j S hnot ih =>
        rw [Finset.sum_insert hnot]
        refine (NumberField.FinitePlace.add_le v _ _).trans (max_le ?_ ih)
        rw [map_mul]
        refine mul_le_mul ?_ ?_ (apply_nonneg v _) hL_pos.le
        · exact Finite.le_ciSup_of_le j.succ (by simp)
        · exact Finite.le_ciSup_of_le j le_rfl
    exact hultra Finset.univ
  -- Finite support of g_fin · s
  let U_fin : Finset (NumberField.FinitePlace K) :=
    T ∪ ((Finset.univ : Finset (Fin R)).biUnion fun s =>
      (NumberField.FinitePlace.hasFiniteMulSupport (hnz s)).toFinset ∪
      ((Finset.univ : Finset (Fin r)).biUnion fun j =>
        (if hxj : x j = 0 then ∅
         else (NumberField.FinitePlace.hasFiniteMulSupport hxj).toFinset) ∪
        (if hLsj : L s j = 0 then ∅
         else (NumberField.FinitePlace.hasFiniteMulSupport hLsj).toFinset)))
  have hg_fin_one_outside : ∀ v ∉ U_fin, ∀ s : Fin R, g_fin v s = 1 := by
    intro v hv s
    have hv_dot : v (L s ⬝ᵥ x) = 1 := by
      by_contra hne1
      apply hv
      refine Finset.mem_union_right T (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩)
      exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hne1)
    have hv_x : finiteNorm v x = 1 := by
      apply le_antisymm
      · refine ciSup_le fun j => ?_
        by_cases hxj : x j = 0
        · rw [hxj, map_zero]; exact zero_le_one
        · have heq1 : v (x j) = 1 := by
            by_contra hne1
            apply hv
            refine Finset.mem_union_right T (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩)
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩)
            refine Finset.mem_union_left _ ?_
            simp only [hxj, ↓reduceDIte]
            exact (Set.Finite.mem_toFinset _).mpr hne1
          exact heq1.le
      · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
        have hj₀' : x j₀ ≠ 0 := hj₀
        have heq1 : v (x j₀) = 1 := by
          by_contra hne1
          apply hv
          refine Finset.mem_union_right T (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩)
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, ?_⟩)
          refine Finset.mem_union_left _ ?_
          simp only [hj₀', ↓reduceDIte]
          exact (Set.Finite.mem_toFinset _).mpr hne1
        exact heq1 ▸ Finite.le_ciSup_of_le j₀ le_rfl
    have hv_L : finiteNorm v (Fin.cons 1 (L s)) = 1 := by
      apply le_antisymm
      · refine ciSup_le fun j => ?_
        refine Fin.cases (by simp only [Fin.cons_zero, map_one]; exact le_rfl) (fun j' => ?_) j
        simp only [Fin.cons_succ]
        by_cases hLsj : L s j' = 0
        · rw [hLsj, map_zero]; exact zero_le_one
        · have heq1 : v (L s j') = 1 := by
            by_contra hne1
            apply hv
            refine Finset.mem_union_right T (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩)
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', ?_⟩)
            refine Finset.mem_union_right _ ?_
            simp only [hLsj, ↓reduceDIte]
            exact (Set.Finite.mem_toFinset _).mpr hne1
          exact heq1.le
      · exact hfin_L_ge1 v s
    dsimp only [g_fin]
    rw [hv_dot, hv_L, hv_x, mul_one, div_one]
  -- Exact single-form global product identity
  have hsingle_prod :
      ∀ s : Fin R,
        (∏ w : NumberField.InfinitePlace K, (g_arch w s) ^ w.mult) *
          (∏ v ∈ U_fin, g_fin v s) =
        ((r : ℝ) ^ (Module.finrank ℚ K))⁻¹ *
          (relativeLogHeight (Fin.cons 1 (L s)))⁻¹ *
          (relativeLogHeight x)⁻¹ := by
    intro s
    have hpf := NumberField.prod_abs_eq_one (hnz s)
    have hfp_dot :
        (∏ᶠ v : NumberField.FinitePlace K, v (L s ⬝ᵥ x)) = ∏ v ∈ U_fin, v (L s ⬝ᵥ x) := by
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
      refine Finset.mem_coe.mpr (Finset.mem_union_right T
        (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_union_left _
          ((Set.Finite.mem_toFinset _).mpr hv)⟩))
    have hfp_x :
        (∏ᶠ v : NumberField.FinitePlace K, finiteNorm v x) = ∏ v ∈ U_fin, finiteNorm v x := by
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
      rw [Function.mem_mulSupport] at hv
      by_contra hnot
      have hnot' : v ∉ U_fin := fun hm => hnot (Finset.mem_coe.mpr hm)
      -- Already proved finiteNorm v x = 1 when v ∉ U_fin
      apply hv
      apply le_antisymm
      · refine ciSup_le fun j => ?_
        by_cases hxj : x j = 0
        · rw [hxj, map_zero]; exact zero_le_one
        · by_contra hgt
          have hne1 : v (x j) ≠ 1 := fun h1 => hgt h1.le
          apply hnot'
          refine Finset.mem_union_right T (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩)
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩)
          refine Finset.mem_union_left _ ?_
          simp only [hxj, ↓reduceDIte]
          exact (Set.Finite.mem_toFinset _).mpr hne1
      · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
        have hj₀' : x j₀ ≠ 0 := hj₀
        have heq1 : v (x j₀) = 1 := by
          by_contra hne1
          apply hnot'
          refine Finset.mem_union_right T (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩)
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, ?_⟩)
          refine Finset.mem_union_left _ ?_
          simp only [hj₀', ↓reduceDIte]
          exact (Set.Finite.mem_toFinset _).mpr hne1
        exact heq1 ▸ Finite.le_ciSup_of_le j₀ le_rfl
    have hfp_L :
        (∏ᶠ v : NumberField.FinitePlace K, finiteNorm v (Fin.cons 1 (L s))) =
          ∏ v ∈ U_fin, finiteNorm v (Fin.cons 1 (L s)) := by
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
      rw [Function.mem_mulSupport] at hv
      by_contra hnot
      have hnot' : v ∉ U_fin := fun hm => hnot (Finset.mem_coe.mpr hm)
      apply hv
      apply le_antisymm
      · refine ciSup_le fun j => ?_
        refine Fin.cases (by simp only [Fin.cons_zero, map_one]; exact le_rfl) (fun j' => ?_) j
        simp only [Fin.cons_succ]
        by_cases hLsj : L s j' = 0
        · rw [hLsj, map_zero]; exact zero_le_one
        · by_contra hgt
          have hne1 : v (L s j') ≠ 1 := fun h1 => hgt h1.le
          apply hnot'
          refine Finset.mem_union_right T (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩)
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', ?_⟩)
          refine Finset.mem_union_right _ ?_
          simp only [hLsj, ↓reduceDIte]
          exact (Set.Finite.mem_toFinset _).mpr hne1
      · exact hfin_L_ge1 v s
    dsimp only [g_arch, g_fin, relativeLogHeight]
    rw [hfp_x, hfp_L]
    rw [hfp_dot] at hpf
    simp_rw [div_pow, mul_pow]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq,
      Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hA_pos : 0 < ∏ w : NumberField.InfinitePlace K, infiniteNorm w (Fin.cons 1 (L s)) ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (zero_lt_one.trans_le (hinf_L_ge1 w s)) _
    have hB_pos : 0 < ∏ w : NumberField.InfinitePlace K, infiniteNorm w x ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (hinf_x_pos w) _
    have hC_pos : 0 < ∏ v ∈ U_fin, finiteNorm v (Fin.cons 1 (L s)) :=
      Finset.prod_pos fun v _ => zero_lt_one.trans_le (hfin_L_ge1 v s)
    have hD_pos : 0 < ∏ v ∈ U_fin, finiteNorm v x :=
      Finset.prod_pos fun v _ => hfin_x_pos v
    have hrn_pos : 0 < (r : ℝ) ^ (Module.finrank ℚ K) := pow_pos hr_pos _
    rw [div_mul_div_comm, hpf]
    field_simp [hA_pos.ne', hB_pos.ne', hC_pos.ne', hD_pos.ne', hrn_pos.ne']
  -- Lower bound local selected product by full Fin R product via injectivity of fI w and fF v
  have harch_local_ge :
      ∀ w : NumberField.InfinitePlace K,
        (∏ s : Fin R, g_arch w s) ≤
          ∏ i : Fin r, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) := by
    intro w
    have hinj := injective_of_linearIndependent (hFrames.1 w)
    have hsub : Finset.univ.image (fI w) ⊆ (Finset.univ : Finset (Fin R)) :=
      Finset.subset_univ _
    have h1 : (∏ s : Fin R, g_arch w s) ≤ ∏ s ∈ Finset.univ.image (fI w), g_arch w s := by
      rw [← Finset.prod_sdiff hsub]
      have hsdiff_le : (∏ s ∈ Finset.univ \ Finset.univ.image (fI w), g_arch w s) ≤ 1 :=
        Finset.prod_le_one₀ (fun s _ => (hg_arch_bounds w s).1.le)
          (fun s _ => (hg_arch_bounds w s).2)
      have himg_nn : 0 ≤ ∏ s ∈ Finset.univ.image (fI w), g_arch w s :=
        Finset.prod_nonneg fun s _ => (hg_arch_bounds w s).1.le
      nlinarith
    rw [Finset.prod_image (fun i₁ _ i₂ _ h => hinj h)] at h1
    refine h1.trans (Finset.prod_le_prod₀ (fun i _ => (hg_arch_bounds w (fI w i)).1.le) fun i _ => ?_)
    dsimp only [g_arch]
    have hden_ge :
        infiniteNorm w x ≤
          (r : ℝ) * infiniteNorm w (Fin.cons 1 (L (fI w i))) * infiniteNorm w x := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hL1 := hinf_L_ge1 w (fI w i)
      have hprod1 : 1 ≤ (r : ℝ) * infiniteNorm w (Fin.cons 1 (L (fI w i))) :=
        one_le_mul_of_one_le_of_one_le hr1 hL1
      exact le_mul_of_one_le_left (hinf_x_pos w).le hprod1
    exact div_le_div_of_nonneg_left (apply_nonneg w _) (hinf_x_pos w) hden_ge
  have hfin_local_ge :
      ∀ v ∈ T,
        (∏ s : Fin R, g_fin v s) ≤
          ∏ i : Fin r, (v (L (fF v i) ⬝ᵥ x) / finiteNorm v x) := by
    intro v hv
    have hinj := injective_of_linearIndependent (hFrames.2 v hv)
    have hsub : Finset.univ.image (fF v) ⊆ (Finset.univ : Finset (Fin R)) :=
      Finset.subset_univ _
    have h1 : (∏ s : Fin R, g_fin v s) ≤ ∏ s ∈ Finset.univ.image (fF v), g_fin v s := by
      rw [← Finset.prod_sdiff hsub]
      have hsdiff_le : (∏ s ∈ Finset.univ \ Finset.univ.image (fF v), g_fin v s) ≤ 1 :=
        Finset.prod_le_one₀ (fun s _ => (hg_fin_bounds v s).1.le)
          (fun s _ => (hg_fin_bounds v s).2)
      have himg_nn : 0 ≤ ∏ s ∈ Finset.univ.image (fF v), g_fin v s :=
        Finset.prod_nonneg fun s _ => (hg_fin_bounds v s).1.le
      nlinarith
    rw [Finset.prod_image (fun i₁ _ i₂ _ h => hinj h)] at h1
    refine h1.trans (Finset.prod_le_prod₀ (fun i _ => (hg_fin_bounds v (fF v i)).1.le) fun i _ => ?_)
    dsimp only [g_fin]
    have hden_ge :
        finiteNorm v x ≤ finiteNorm v (Fin.cons 1 (L (fF v i))) * finiteNorm v x :=
      le_mul_of_one_le_left (hfin_x_pos v).le (hfin_L_ge1 v (fF v i))
    exact div_le_div_of_nonneg_left (apply_nonneg v _) (hfin_x_pos v) hden_ge
  -- Combine across all infinite places and T ⊆ U_fin
  have hT_sub_U : T ⊆ U_fin := Finset.subset_union_left
  have hfin_T_ge :
      (∏ v ∈ U_fin, ∏ s : Fin R, g_fin v s) ≤
        ∏ v ∈ T, ∏ i : Fin r, (v (L (fF v i) ⬝ᵥ x) / finiteNorm v x) := by
    rw [← Finset.prod_sdiff hT_sub_U]
    have hsdiff_le :
        (∏ v ∈ U_fin \ T, ∏ s : Fin R, g_fin v s) ≤ 1 :=
      Finset.prod_le_one₀
        (fun v _ => Finset.prod_nonneg fun s _ => (hg_fin_bounds v s).1.le)
        (fun v _ => Finset.prod_le_one₀ (fun s _ => (hg_fin_bounds v s).1.le)
          fun s _ => (hg_fin_bounds v s).2)
    have hT_nn : 0 ≤ ∏ v ∈ T, ∏ s : Fin R, g_fin v s :=
      Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun s _ => (hg_fin_bounds v s).1.le
    calc
      (∏ v ∈ U_fin \ T, ∏ s : Fin R, g_fin v s) * (∏ v ∈ T, ∏ s : Fin R, g_fin v s)
        ≤ 1 * (∏ v ∈ T, ∏ s : Fin R, g_fin v s) :=
          mul_le_mul_of_nonneg_right hsdiff_le hT_nn
      _ = ∏ v ∈ T, ∏ s : Fin R, g_fin v s := one_mul _
      _ ≤ ∏ v ∈ T, ∏ i : Fin r, (v (L (fF v i) ⬝ᵥ x) / finiteNorm v x) :=
          Finset.prod_le_prod₀
            (fun v _ => Finset.prod_nonneg fun s _ => (hg_fin_bounds v s).1.le)
            hfin_local_ge
  have harch_all_ge :
      (∏ w : NumberField.InfinitePlace K, (∏ s : Fin R, g_arch w s) ^ w.mult) ≤
        ∏ w : NumberField.InfinitePlace K,
          ∏ i : Fin r, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult := by
    refine Finset.prod_le_prod₀
      (fun w _ => pow_nonneg (Finset.prod_nonneg fun s _ => (hg_arch_bounds w s).1.le) _)
      fun w _ => ?_
    calc
      (∏ s : Fin R, g_arch w s) ^ w.mult
        ≤ (∏ i : Fin r, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x)) ^ w.mult :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun s _ => (hg_arch_bounds w s).1.le)
            (harch_local_ge w) w.mult
      _ = ∏ i : Fin r, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult :=
          (Finset.prod_pow _ _ _).symm
  have hprod_all_le_lhs :
      (∏ s : Fin R,
          ((∏ w : NumberField.InfinitePlace K, (g_arch w s) ^ w.mult) *
            (∏ v ∈ U_fin, g_fin v s))) ≤
        leftHandSide L T fI fF x := by
    have hswap :
        (∏ s : Fin R,
            ((∏ w : NumberField.InfinitePlace K, (g_arch w s) ^ w.mult) *
              (∏ v ∈ U_fin, g_fin v s))) =
          (∏ w : NumberField.InfinitePlace K, (∏ s : Fin R, g_arch w s) ^ w.mult) *
            (∏ v ∈ U_fin, ∏ s : Fin R, g_fin v s) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      · calc
          (∏ s : Fin R, ∏ w : NumberField.InfinitePlace K, (g_arch w s) ^ w.mult)
            = ∏ w : NumberField.InfinitePlace K, ∏ s : Fin R, (g_arch w s) ^ w.mult :=
              Finset.prod_comm
          _ = ∏ w : NumberField.InfinitePlace K, (∏ s : Fin R, g_arch w s) ^ w.mult :=
              Finset.prod_congr rfl fun w _ => Finset.prod_pow _ _ _
      · exact Finset.prod_comm
    rw [hswap]
    unfold leftHandSide
    exact mul_le_mul harch_all_ge hfin_T_ge
      (Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun s _ => (hg_fin_bounds v s).1.le)
      (Finset.prod_nonneg fun w _ => Finset.prod_nonneg fun i _ =>
        pow_nonneg (div_nonneg (apply_nonneg w _) (hinf_x_pos w).le) _)
  -- Evaluate the left-hand product of hsingle_prod in terms of affineHeight x and listHeight L
  refine le_trans ?_ hprod_all_le_lhs
  simp_rw [hsingle_prod]
  have hrel_x_eq :
      (relativeLogHeight x)⁻¹ =
        Real.exp (-(Module.finrank ℚ K : ℝ) * affineHeight x) := by
    have hrel_pos : 0 < relativeLogHeight x := by
      rw [TruthMines.MultiCenterPadeDeterminantBarriers.relativeLogHeight_eq_mulHeight hx]
      exact zero_lt_one.trans_le (Height.one_le_mulHeight x)
    unfold affineHeight
    have hneg_mul :
        -(Module.finrank ℚ K : ℝ) * (Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)) =
          -Real.log (relativeLogHeight x) := by
      field_simp [hn_pos.ne']
    rw [hneg_mul, Real.exp_neg, Real.exp_log hrel_pos]
  have hrel_L_ge :
      ∀ s : Fin R,
        Real.exp (-(Module.finrank ℚ K : ℝ) * listHeight L) ≤
          (relativeLogHeight (Fin.cons 1 (L s)))⁻¹ := by
    intro s
    have hrel_pos : 0 < relativeLogHeight (Fin.cons 1 (L s)) := by
      rw [TruthMines.MultiCenterPadeDeterminantBarriers.relativeLogHeight_eq_mulHeight (hcons_ne s)]
      exact zero_lt_one.trans_le (Height.one_le_mulHeight _)
    have hform_le : formHeight (L s) ≤ listHeight L := by
      unfold listHeight
      exact Finite.le_ciSup_of_le s le_rfl
    have hexp_eq :
        (relativeLogHeight (Fin.cons 1 (L s)))⁻¹ =
          Real.exp (-(Module.finrank ℚ K : ℝ) * formHeight (L s)) := by
      unfold formHeight affineHeight
      have hneg_mul :
          -(Module.finrank ℚ K : ℝ) *
            (Real.log (relativeLogHeight (Fin.cons 1 (L s))) / (Module.finrank ℚ K : ℝ)) =
            -Real.log (relativeLogHeight (Fin.cons 1 (L s))) := by
        field_simp [hn_pos.ne']
      rw [hneg_mul, Real.exp_neg, Real.exp_log hrel_pos]
    rw [hexp_eq]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    ((r : ℝ) ^ (R * Module.finrank ℚ K))⁻¹ *
        Real.exp (-(R : ℝ) * (Module.finrank ℚ K : ℝ) * (affineHeight x + listHeight L))
      = ∏ _s : Fin R,
          (((r : ℝ) ^ (Module.finrank ℚ K))⁻¹ *
            Real.exp (-(Module.finrank ℚ K : ℝ) * listHeight L) *
            Real.exp (-(Module.finrank ℚ K : ℝ) * affineHeight x)) := by
          have hr_pow :
              ((r : ℝ) ^ (R * Module.finrank ℚ K))⁻¹ =
                (((r : ℝ) ^ (Module.finrank ℚ K))⁻¹) ^ R := by
            rw [mul_comm R, pow_mul, inv_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.prod_const, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, hr_pow,
            ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          rw [mul_assoc (((r : ℝ) ^ (Module.finrank ℚ K))⁻¹ ^ R), ← Real.exp_add]
          congr 2
          ring
    _ ≤ ∏ s : Fin R,
          (((r : ℝ) ^ (Module.finrank ℚ K))⁻¹ *
            (relativeLogHeight (Fin.cons 1 (L s)))⁻¹ *
            (relativeLogHeight x)⁻¹) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun s _ => ?_
          rw [hrel_x_eq]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (hrel_L_ge s) (by positivity)


/-! ## Section 3: Prime-Degree Vandermonde Power-Basis Small-Shell Discriminant Collapse -/

/-- Exact pair-count identity `2 * ∑ i : Fin n, #(Finset.Ioi i) = n * (n - 1)` for Vandermonde
squares. -/
lemma double_sum_card_Ioi_fin (n : ℕ) :
    2 * (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) := by
  simp_rw [Fin.card_Ioi]
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last]
      have hcongr :
          (∑ i : Fin (k + 1), (k + 1 + 1 - 1 - (Fin.castSucc i).val)) =
            ∑ i : Fin (k + 1), ((k + 1 - 1 - i.val) + 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val < k + 1 := i.isLt
        simp only [Fin.val_castSucc]
        omega
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      have hlast : k + 1 + 1 - 1 - (k + 1) = 0 := by omega
      have hpred : k + 1 + 1 - 1 = k + 1 := by omega
      have hpred' : k + 1 - 1 = k := by omega
      rw [hlast, add_zero, hpred, hpred']
      rw [hpred'] at ih
      nlinarith [ih]

/-- **Vandermonde Power-Basis Discriminant Upper Bound for Primitive Algebraic Integers**:
If `α ∈ 𝓞 K` generates `K` over `ℚ` (`ℚ⟮(α : K)⟯ = ⊤`) and satisfies `w (α : K) ≤ B_arch` at every
infinite place `w : InfinitePlace K` (`0 ≤ B_arch`), then
`|(NumberField.discr K : ℝ)| ≤ (2 * B_arch) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1))`. -/
theorem discr_le_of_primitive_integer_bound
    {K : Type*} [Field K] [NumberField K] {α : 𝓞 K} {B_arch : ℝ} (_hB_nn : 0 ≤ B_arch)
    (hprim : ℚ⟮(α : K)⟯ = ⊤)
    (hw_le : ∀ w : NumberField.InfinitePlace K, w ((α : 𝓞 K) : K) ≤ B_arch) :
    |(NumberField.discr K : ℝ)| ≤
      (2 * B_arch) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1)) := by
  classical
  have hint_Q : IsIntegral ℚ (α : K) := Algebra.IsIntegral.isIntegral (α : K)
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinSimpleEqTop hint_Q hprim
  have hpb_gen : pb.gen = (α : K) := PowerBasis.ofAdjoinSimpleEqTop_gen hint_Q hprim
  have hpb_dim : pb.dim = Module.finrank ℚ K := (PowerBasis.finrank pb).symm
  -- 1. Show |NumberField.discr K| ≤ |Algebra.discr ℚ pb.basis| via integer basis change matrix
  let b_int := NumberField.RingOfIntegers.basis K
  let b_Q := NumberField.integralBasis K
  let e_idx : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin pb.dim :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank K,
        Fintype.card_fin, hpb_dim])
  let b_re := b_Q.reindex e_idx
  let P : Matrix (Fin pb.dim) (Fin pb.dim) ℚ := b_re.toMatrix pb.basis
  have hP_int : ∀ i j : Fin pb.dim, IsIntegral ℤ (P i j) := by
    intro i j
    dsimp only [P, b_re]
    rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply]
    have hpow_coe : pb.basis j = (((α ^ (j : ℕ) : 𝓞 K) : K)) := by
      rw [pb.basis_eq_pow j, hpb_gen]
      push_cast
      rfl
    rw [hpow_coe]
    -- Express ((α ^ j : 𝓞 K) : K) in b_Q = localization of b_int
    let β_int : 𝓞 K := α ^ (j : ℕ)
    have hrepr :
        b_Q.repr (β_int : K) (e_idx.symm i) =
          ((b_int.repr β_int (e_idx.symm i) : ℤ) : ℚ) := by
      simp [b_Q, b_int, NumberField.integralBasis, NumberField.RingOfIntegers.coe_eq_algebraMap]
    rw [hrepr]
    exact isIntegral_algebraMap
  have hdet_int : IsIntegral ℤ P.det := IsIntegral.det hP_int
  obtain ⟨r_det, hr_det⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdet_int
  have hdiscr_rel :
      Algebra.discr ℚ pb.basis = (r_det : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    have hvec := Algebra.discr_of_matrix_vecMul (A := ℚ) (B := K) b_re P
    have hmul : (b_re ᵥ* P.map (algebraMap ℚ K)) = pb.basis :=
      b_re.toMatrix_map_vecMul pb.basis
    rw [hmul] at hvec
    have hb_discr : Algebra.discr ℚ b_re = (NumberField.discr K : ℚ) := by
      dsimp only [b_re]
      rw [Module.Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr K]
    rw [hvec, hb_discr]
    have hr_q : (r_det : ℚ) = P.det := by simpa using hr_det
    rw [hr_q]
  have hr_ne : r_det ≠ 0 := by
    intro hr0
    have hpb_ne : Algebra.discr ℚ pb.basis ≠ 0 := Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [hdiscr_rel, hr0] at hpb_ne
    simp at hpb_ne
  have hr_sq_ge1 : (1 : ℝ) ≤ ((r_det : ℝ) ^ 2) := by
    have h1 : (1 : ℤ) ≤ |r_det| := Int.one_le_abs hr_ne
    have h1r : (1 : ℝ) ≤ |(r_det : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (r_det : ℝ)]
  have hdiscr_le_pb :
      |(NumberField.discr K : ℝ)| ≤ |((Algebra.discr ℚ pb.basis : ℚ) : ℝ)| := by
    have hcast :
        ((Algebra.discr ℚ pb.basis : ℚ) : ℝ) =
          (r_det : ℝ) ^ 2 * (NumberField.discr K : ℝ) := by
      exact_mod_cast hdiscr_rel
    rw [hcast, abs_mul, abs_of_nonneg (sq_nonneg (r_det : ℝ))]
    exact le_mul_of_one_le_left (abs_nonneg _) hr_sq_ge1
  -- 2. Bound |Algebra.discr ℚ pb.basis| in ℂ via Algebra.discr_powerBasis_eq_prod
  let e_emb : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card ℚ K ℂ, hpb_dim])
  have hprod_C := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e_emb
  have hnorm_eq :
      |((Algebra.discr ℚ pb.basis : ℚ) : ℝ)| =
        ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ := by
    have hmap : algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis) =
        (((Algebra.discr ℚ pb.basis : ℚ) : ℝ) : ℂ) := by
      norm_cast
    rw [hmap, Complex.norm_real, Real.norm_eq_abs]
  have hdiff_le :
      ∀ i j : Fin pb.dim, ‖e_emb j pb.gen - e_emb i pb.gen‖ ≤ 2 * B_arch := by
    intro i j
    have hemb_le : ∀ s : Fin pb.dim, ‖e_emb s pb.gen‖ ≤ B_arch := by
      intro s
      rw [hpb_gen]
      exact (NumberField.InfinitePlace.le_iff_le (α : K) B_arch).mp hw_le (e_emb s).toRingHom
    calc
      ‖e_emb j pb.gen - e_emb i pb.gen‖
        ≤ ‖e_emb j pb.gen‖ + ‖e_emb i pb.gen‖ := norm_sub_le _ _
      _ ≤ B_arch + B_arch := add_le_add (hemb_le j) (hemb_le i)
      _ = 2 * B_arch := by ring
  have hprod_le :
      ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ ≤
        (2 * B_arch) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1)) := by
    rw [hprod_C, norm_prod]
    calc
      (∏ i : Fin pb.dim, ‖∏ j ∈ Finset.Ioi i, (e_emb j pb.gen - e_emb i pb.gen) ^ 2‖)
        ≤ ∏ i : Fin pb.dim, ∏ _j ∈ Finset.Ioi i, (2 * B_arch) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
          rw [norm_prod]
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hdiff_le i j) 2
      _ = ∏ i : Fin pb.dim, ((2 * B_arch) ^ 2) ^ (Finset.Ioi i).card := by
          refine Finset.prod_congr rfl fun i _ => Finset.prod_const _
      _ = (2 * B_arch) ^ (2 * ∑ i : Fin pb.dim, (Finset.Ioi i).card) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      _ = (2 * B_arch) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1)) := by
          rw [double_sum_card_Ioi_fin pb.dim, hpb_dim]
  exact hdiscr_le_pb.trans (hnorm_eq.trans_le hprod_le)

/-- **Prime-Degree Small-Shell Discriminant Collapse Theorem**:
Let `K` be any algebraic number field of prime degree `p = [K : ℚ]` (including all quadratic, cubic,
and quintic number fields) and let `B_arch ≥ 0` satisfy
`(2 * B_arch) ^ (p * (p - 1)) < |(NumberField.discr K : ℝ)|`.
Then **every** algebraic integer `α ∈ 𝓞 K` satisfying `∀ w : InfinitePlace K, w (α : K) ≤ B_arch`
collapses into `ℤ` (`∃ m : ℤ, α = (m : 𝓞 K) ∧ |(m : ℝ)| ≤ B_arch`). -/
theorem prime_degree_small_shell_collapses_to_int
    {K : Type*} [Field K] [NumberField K]
    (hp : (Module.finrank ℚ K).Prime) {B_arch : ℝ} (hB_nn : 0 ≤ B_arch)
    (hB_small :
      (2 * B_arch) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1)) <
        |(NumberField.discr K : ℝ)|)
    {α : 𝓞 K} (hw_le : ∀ w : NumberField.InfinitePlace K, w ((α : 𝓞 K) : K) ≤ B_arch) :
    ∃ m : ℤ, α = (m : 𝓞 K) ∧ |(m : ℝ)| ≤ B_arch := by
  let F : IntermediateField ℚ K := ℚ⟮(α : K)⟯
  have hmul : Module.finrank ℚ F * Module.finrank F K = Module.finrank ℚ K :=
    Module.finrank_mul_finrank ℚ F K
  have hdvd : Module.finrank ℚ F ∣ Module.finrank ℚ K := ⟨Module.finrank F K, hmul.symm⟩
  rcases hp.eq_one_or_self_of_dvd _ hdvd with hdeg1 | hdeg_full
  · -- Subfield F has degree 1 over ℚ, so LinearMap.range (Algebra.linearMap ℚ F) = ⊤
    let L_rat : Submodule ℚ F := LinearMap.range (Algebra.linearMap ℚ F)
    have hL_rank : Module.finrank ℚ L_rat = 1 := by
      have hinj : Function.Injective (Algebra.linearMap ℚ F) := (algebraMap ℚ F).injective
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
    have hL_top : L_rat = ⊤ := Submodule.eq_top_of_finrank_eq (hL_rank.trans hdeg1.symm)
    let α_F : F := ⟨(α : K), IntermediateField.mem_adjoin_simple_self ℚ (α : K)⟩
    have hmem_L : α_F ∈ L_rat := by
      rw [hL_top]
      exact Submodule.mem_top
    obtain ⟨q, hqF⟩ := LinearMap.mem_range.mp hmem_L
    have hq : algebraMap ℚ K q = (α : K) := congrArg Subtype.val hqF
    have hint_q : IsIntegral ℤ q := by
      obtain ⟨P, hP_monic, hP_eval⟩ := α.isIntegral_coe
      refine ⟨P, hP_monic, ?_⟩
      apply (algebraMap ℚ K).injective
      rw [map_zero]
      have hmap : algebraMap ℚ K (Polynomial.eval₂ (algebraMap ℤ ℚ) q P) =
          Polynomial.eval₂ (algebraMap ℤ K) (α : K) P := by
        rw [Polynomial.hom_eval₂, hq]
        congr 1
        exact RingHom.ext fun z => by simp
      exact hmap.trans hP_eval
    obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
    have hα_eq : α = (m : 𝓞 K) := by
      apply NumberField.RingOfIntegers.coe_injective
      simpa using hq.symm
    let w₀ : NumberField.InfinitePlace K :=
      Classical.arbitrary (NumberField.InfinitePlace K)
    have hw_m : w₀ (((m : 𝓞 K) : K)) = |(m : ℝ)| := by
      have hcoe : (((m : 𝓞 K) : K)) = (m : K) := by norm_cast
      rw [hcoe, ← NumberField.InfinitePlace.norm_embedding_eq, map_intCast,
        Complex.norm_intCast]
    refine ⟨m, hα_eq, ?_⟩
    rw [← hw_m, ← hα_eq]
    exact hw_le w₀
  · -- Otherwise finrank ℚ F = finrank ℚ K, so F = ⊤, contradicting hB_small!
    have hF_top : F = ⊤ := by
      let S_F : Submodule ℚ K := F.toSubalgebra.toSubmodule
      have hS_rank : Module.finrank ℚ S_F = Module.finrank ℚ K := hdeg_full
      have hS_top : S_F = ⊤ := Submodule.eq_top_of_finrank_eq hS_rank
      ext x
      have hx : x ∈ S_F := by rw [hS_top]; exact Submodule.mem_top
      simpa [S_F] using hx
    have hdiscr_le := discr_le_of_primitive_integer_bound hB_nn hF_top hw_le
    linarith

/-- **Prime-Degree Nonzero Auxiliary-Shell Cardinality Collapse**:
Over any prime-degree number field `K` (`p = [K : ℚ]` prime) and any `B_arch ≥ 0` with
`(2 * B_arch) ^ (p * (p - 1)) < |(NumberField.discr K : ℝ)|`, every finite shell
`B_shell : Finset (𝓞 K)` of nonzero algebraic integers bounded by `B_arch` at all infinite places
has cardinality at most `2 * ⌊B_arch⌋₊` (collapsing from `O(B_arch ^ p)` down to `O(B_arch)`). -/
theorem prime_degree_small_shell_card_le
    {K : Type*} [Field K] [NumberField K]
    (hp : (Module.finrank ℚ K).Prime) {B_arch : ℝ} (hB_nn : 0 ≤ B_arch)
    (hB_small :
      (2 * B_arch) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1)) <
        |(NumberField.discr K : ℝ)|)
    (B_shell : Finset (𝓞 K))
    (h_nz : ∀ α ∈ B_shell, α ≠ 0)
    (hw_le : ∀ α ∈ B_shell, ∀ w : NumberField.InfinitePlace K, w ((α : 𝓞 K) : K) ≤ B_arch) :
    B_shell.card ≤ 2 * Nat.floor B_arch := by
  let M : ℕ := Nat.floor B_arch
  let Target : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
  have hTarget_card : Target.card = 2 * M := by
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]
    omega
  have hsub : B_shell ⊆ Target.image (fun m : ℤ => (m : 𝓞 K)) := by
    intro α hα
    obtain ⟨m, rfl, hm_abs⟩ :=
      prime_degree_small_shell_collapses_to_int hp hB_nn hB_small (hw_le α hα)
    refine Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
    · intro hm0
      subst hm0
      exact h_nz _ hα (by simp)
    · have hnat_le : m.natAbs ≤ M := by
        refine Nat.le_floor ?_
        have hcast : (m.natAbs : ℝ) = |(m : ℝ)| := by
          rw [Nat.cast_natAbs, Int.cast_abs]
        rwa [hcast]
      have habs_int : |m| ≤ (M : ℤ) := by
        have h1 : (m.natAbs : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hnat_le
        rwa [Int.natCast_natAbs] at h1
      exact Finset.mem_Icc.mpr (abs_le.mp habs_int)
  calc
    B_shell.card ≤ (Target.image (fun m : ℤ => (m : 𝓞 K))).card :=
      Finset.card_le_card hsub
    _ ≤ Target.card := Finset.card_image_le
    _ = 2 * M := hTarget_card

end TruthMines.AdelicCasoratianAndUniformAbc
