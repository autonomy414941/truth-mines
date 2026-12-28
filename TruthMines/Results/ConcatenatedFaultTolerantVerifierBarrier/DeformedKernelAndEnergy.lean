module

public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CoherentLightconeSoundness
public import TruthMines.Results.ABN24SuperpolynomialBarrier.FrustrationFreeGroundState
public import TruthMines.Results.ABN24SuperpolynomialBarrier.BulkBellDistribution
public import TruthMines.Results.ABN24SuperpolynomialBarrier.RotatedBellEnergy

/-!
# Injective-PEPS Kernel Characterization, Norm-`1` Rescaled Bounds, and Concatenated Threshold Energy

Establishes the full deformed-PEPS and Hamiltonian-kernel results for
`Claim.abn24_fault_tolerant_verifier_soundness_barrier`:
1. Exact i.i.d. product Bell probability measure (`singleBellProb`) on `Fin D × Fin n → ABNBellLabel`
   with pairwise-disjoint region factorization, union bounds, `≥ 2`-of-`k` squaring bounds, and
   `3^L`-branch majority exponential tail bounds;
2. General `ABN24` Bell-expanded vector families (`abnBellFamilyVec`) and shifted-EPR PEPS states
   (`abnPEPSVec`), proving isometric inner-product preservation, universal `abnRegionBellProj` and
   `abnHLow` bounds, frustration-free zero energy, and the converse injective-PEPS kernel theorem
   `0 < δ → expVal (abnHParent hD a layers δ) Φ = 0 → ∃ ξ, ABNInitValid a ξ ∧ Φ = abnPEPSVec layers δ ξ`;
3. Exact kernel equivalence and `L²` kernel-difference energy bounds for arbitrary
   `IsKernelNormOneRescaled` check rescalings `abnRescaledHParent` as well as `abnHParent`;
4. Mid-circuit `concatShorSign` cut state `Ψ_no` at the idle memory slice `ℓMem = 6L + 1`, its
   pointwise Bell-wise orthogonality to `ker(abnHParent false)`, and its recursive off-path
   sibling-shielding `exp(-c_exp · L(D) · log D)` parent and rescaled-parent energy bounds; and
5. Recursive `[[9^L, 1, 3^L]]` `Dec16` + `MAJ_3` fault-tree output soundness and completeness on
   `Ψgs_yes_acc`, `Ψgs_yes_rej`, `Ψgs_no`, `ker(abnHParent false)`, and `Ψ_no`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. Product Bell Probability Measure and Pairwise-Disjoint Region Factorization -/

/-- Single-location shifted-EPR Bell probability `p(.bI) = 1 / (1 + 3 δ^2)` and
`p(q ≠ .bI) = δ^2 / (1 + 3 δ^2)`. -/
def singleBellProb (δ : ℝ) (q : ABNBellLabel) : ℝ :=
  (if q = .bI then (1 : ℝ) else δ ^ 2) / (1 + 3 * δ ^ 2)

theorem singleBellProb_nonneg (δ : ℝ) (q : ABNBellLabel) :
    0 ≤ singleBellProb δ q := by
  unfold singleBellProb
  have hden : 0 < 1 + 3 * δ ^ 2 := by positivity
  apply div_nonneg _ hden.le
  split_ifs <;> positivity

theorem sum_singleBellProb (δ : ℝ) :
    (∑ q : ABNBellLabel, singleBellProb δ q) = 1 := by
  have hden : 0 < 1 + 3 * δ ^ 2 := by positivity
  unfold singleBellProb
  have huniv : (Finset.univ : Finset ABNBellLabel) = {.bI, .bX, .bXZ, .bZ} := rfl
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, ↓reduceIte]
  field_simp [hden.ne']
  ring

theorem sum_singleBellProb_ne_bI (δ : ℝ) :
    (∑ q : ABNBellLabel, if q ≠ .bI then singleBellProb δ q else 0) =
      (3 * δ ^ 2) / (1 + 3 * δ ^ 2) := by
  have hden : 0 < 1 + 3 * δ ^ 2 := by positivity
  unfold singleBellProb
  have huniv : (Finset.univ : Finset ABNBellLabel) = {.bI, .bX, .bXZ, .bZ} := rfl
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, ne_eq, not_true_eq_false, ↓reduceIte]
  field_simp [hden.ne']
  ring

theorem blockBellWeight_sq_eq_prod_singleBellProb {m D : ℕ} (δ : ℝ)
    (P : Fin D × Fin m → ABNBellLabel) :
    (blockBellWeight δ P) ^ 2 =
      ∏ loc : Fin D × Fin m, singleBellProb δ (P loc) := by
  have hpos : 0 < 1 + 3 * δ ^ 2 := by positivity
  unfold blockBellWeight singleBellProb
  rw [mul_pow, ← pow_mul, mul_comm (D * m) 2, pow_mul, inv_pow, Real.sq_sqrt hpos.le]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, div_eq_inv_mul,
    ← pow_mul δ, mul_comm _ 2, pow_mul δ 2, inv_pow]

/-- Exact marginalization of the i.i.d. Bell measure onto a subset `A ⊆ Fin D × Fin m`:
for any function `F : (Fin D × Fin m → ABNBellLabel) → ℝ` depending only on `P|_A`,
`∑_P F(P) · w(P)^2 = ∑_{p : A → ABNBellLabel} F(extend p) · ∏_{loc ∈ A} singleBellProb δ (p loc)`. -/
theorem sum_blockBellWeight_sq_on_region {m D : ℕ} (δ : ℝ)
    (A : Finset (Fin D × Fin m))
    (f : (A → ABNBellLabel) → ℝ) :
    (∑ P : Fin D × Fin m → ABNBellLabel,
      f (fun loc : A => P loc.1) * (blockBellWeight δ P) ^ 2) =
    ∑ p : A → ABNBellLabel,
      f p * ∏ loc : A, singleBellProb δ (p loc) := by
  let e : (Fin D × Fin m → ABNBellLabel) ≃
      (A → ABNBellLabel) × ({loc : Fin D × Fin m // loc ∉ A} → ABNBellLabel) :=
    { toFun := fun P => (fun loc => P loc.1, fun loc => P loc.1)
      invFun := fun pq loc =>
        if h : loc ∈ A then pq.1 ⟨loc, h⟩ else pq.2 ⟨loc, h⟩
      left_inv := fun P => by
        funext loc
        by_cases h : loc ∈ A <;> simp [h]
      right_inv := fun ⟨p, q⟩ => by
        ext ⟨loc, h⟩
        · simp [h]
        · simp [h] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hterm : ∀ q : {loc : Fin D × Fin m // loc ∉ A} → ABNBellLabel,
      f (fun loc : A => e.symm (p, q) loc.1) * (blockBellWeight δ (e.symm (p, q))) ^ 2 =
      (f p * ∏ loc : A, singleBellProb δ (p loc)) *
        ∏ loc : {loc : Fin D × Fin m // loc ∉ A}, singleBellProb δ (q loc) := by
    intro q
    have hf : (fun loc : A => e.symm (p, q) loc.1) = p := by
      funext ⟨loc, h⟩; simp [e, h]
    rw [hf, blockBellWeight_sq_eq_prod_singleBellProb, mul_assoc]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun loc => loc ∈ A)]
    have hA : (∏ x ∈ Finset.univ.filter (fun loc => loc ∈ A),
        singleBellProb δ (e.symm (p, q) x)) =
        ∏ loc : A, singleBellProb δ (p loc) := by
      have hfeq : Finset.univ.filter (fun loc : Fin D × Fin m => loc ∈ A) = A := by
        ext loc; simp
      rw [hfeq, ← Finset.prod_attach A]
      refine Finset.prod_congr rfl fun ⟨loc, h⟩ _ => by simp [e, h]
    have hAc : (∏ x ∈ Finset.univ.filter (fun loc => loc ∉ A),
        singleBellProb δ (e.symm (p, q) x)) =
        ∏ loc : {loc : Fin D × Fin m // loc ∉ A}, singleBellProb δ (q loc) := by
      let Ac : Finset (Fin D × Fin m) := Finset.univ.filter fun loc => loc ∉ A
      let heq_sub : {loc : Fin D × Fin m // loc ∉ A} ≃ Ac :=
        { toFun := fun ⟨loc, h⟩ => ⟨loc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          invFun := fun ⟨loc, h⟩ => ⟨loc, (Finset.mem_filter.mp h).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Equiv.prod_comp heq_sub.symm]
      change (∏ x ∈ Ac, singleBellProb δ (e.symm (p, q) x)) =
        ∏ loc : Ac, singleBellProb δ (q (heq_sub.symm loc))
      rw [← Finset.prod_attach Ac]
      refine Finset.prod_congr rfl fun ⟨loc, h⟩ _ => ?_
      have hn : loc ∉ A := (Finset.mem_filter.mp h).2
      simp [e, hn, heq_sub]
    rw [hA, hAc]
  simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum, sum_singleBellProb, Finset.prod_const_one,
    mul_one]

/-- Single-location non-`.bI` Bell probability is at most `3 * δ ^ 2`. -/
theorem prob_single_ne_bI_le {m D : ℕ} (δ : ℝ) (loc₀ : Fin D × Fin m) :
    (∑ P : Fin D × Fin m → ABNBellLabel,
      if P loc₀ ≠ .bI then (blockBellWeight δ P) ^ 2 else 0) ≤ 3 * δ ^ 2 := by
  have hrew : (∑ P : Fin D × Fin m → ABNBellLabel,
      if P loc₀ ≠ .bI then (blockBellWeight δ P) ^ 2 else 0) =
      ∑ P : Fin D × Fin m → ABNBellLabel,
        (if P loc₀ ≠ .bI then (1 : ℝ) else 0) * (blockBellWeight δ P) ^ 2 := by
    refine Finset.sum_congr rfl fun P _ => by split_ifs <;> ring
  rw [hrew]
  let f : (({loc₀} : Finset (Fin D × Fin m)) → ABNBellLabel) → ℝ :=
    fun p => if p ⟨loc₀, Finset.mem_singleton_self loc₀⟩ ≠ .bI then 1 else 0
  have hreg := sum_blockBellWeight_sq_on_region δ ({loc₀} : Finset (Fin D × Fin m)) f
  rw [hreg]
  let e1 : (({loc₀} : Finset (Fin D × Fin m)) → ABNBellLabel) ≃ ABNBellLabel :=
    { toFun := fun p => p ⟨loc₀, Finset.mem_singleton_self loc₀⟩
      invFun := fun q _ => q
      left_inv := fun p => by
        funext ⟨x, hx⟩
        have hxeq : x = loc₀ := Finset.mem_singleton.mp hx
        subst hxeq; rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e1.symm]
  have hpt : ∀ q : ABNBellLabel,
      f (e1.symm q) *
        (∏ loc : ({loc₀} : Finset (Fin D × Fin m)), singleBellProb δ (e1.symm q loc)) =
      if q ≠ .bI then singleBellProb δ q else 0 := by
    intro q
    have huniv : (Finset.univ : Finset ({loc₀} : Finset (Fin D × Fin m))) =
        {⟨loc₀, Finset.mem_singleton_self loc₀⟩} := by
      ext ⟨z, hz⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp hz
    rw [huniv, Finset.prod_singleton]
    dsimp [f, e1]
    split_ifs <;> ring
  simp_rw [hpt, sum_singleBellProb_ne_bI]
  have hden : 1 ≤ 1 + 3 * δ ^ 2 := by nlinarith [sq_nonneg δ]
  exact div_le_self (by positivity) hden

/-- Union bound for the probability that any location in `S ⊆ Fin D × Fin m` has a non-`.bI`
Bell label: `Pr[∃ loc ∈ S, P loc ≠ .bI] ≤ 3 * |S| * δ^2`. -/
theorem prob_exists_nonBI_le {m D : ℕ} (δ : ℝ) (S : Finset (Fin D × Fin m)) :
    (∑ P : Fin D × Fin m → ABNBellLabel,
      if ∃ loc ∈ S, P loc ≠ .bI then (blockBellWeight δ P) ^ 2 else 0) ≤
    3 * (S.card : ℝ) * δ ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert loc₀ s hnot ih =>
      have hpt : ∀ P : Fin D × Fin m → ABNBellLabel,
          (if ∃ loc ∈ insert loc₀ s, P loc ≠ .bI then (blockBellWeight δ P) ^ 2 else 0) ≤
          (if P loc₀ ≠ .bI then (blockBellWeight δ P) ^ 2 else 0) +
            (if ∃ loc ∈ s, P loc ≠ .bI then (blockBellWeight δ P) ^ 2 else 0) := by
        intro P
        have hw : 0 ≤ (blockBellWeight δ P) ^ 2 := sq_nonneg _
        split_ifs with hins h0 hs hs h0 hs hs
        · linarith
        · linarith
        · linarith
        · exfalso
          rcases hins with ⟨l, hl, hne⟩
          rcases Finset.mem_insert.mp hl with rfl | hls
          · exact h0 hne
          · exact hs ⟨l, hls, hne⟩
        · linarith
        · linarith
        · linarith
        · linarith
      calc
        (∑ P, if ∃ loc ∈ insert loc₀ s, P loc ≠ .bI then (blockBellWeight δ P) ^ 2 else 0)
          ≤ ∑ P, ((if P loc₀ ≠ .bI then (blockBellWeight δ P) ^ 2 else 0) +
              (if ∃ loc ∈ s, P loc ≠ .bI then (blockBellWeight δ P) ^ 2 else 0)) :=
            Finset.sum_le_sum fun P _ => hpt P
        _ = (∑ P, if P loc₀ ≠ .bI then (blockBellWeight δ P) ^ 2 else 0) +
              (∑ P, if ∃ loc ∈ s, P loc ≠ .bI then (blockBellWeight δ P) ^ 2 else 0) :=
            Finset.sum_add_distrib
        _ ≤ 3 * δ ^ 2 + 3 * (s.card : ℝ) * δ ^ 2 :=
            add_le_add (prob_single_ne_bI_le δ loc₀) ih
        _ = 3 * ((insert loc₀ s).card : ℝ) * δ ^ 2 := by
            rw [Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
            ring

/-- Exact factorization for two disjoint region functionals under `(blockBellWeight δ P)^2`. -/
theorem sum_blockBellWeight_sq_mul_disjoint {m D : ℕ} (δ : ℝ)
    {A B : Finset (Fin D × Fin m)} (hdisj : Disjoint A B)
    (f : (A → ABNBellLabel) → ℝ) (g : (B → ABNBellLabel) → ℝ) :
    (∑ P : Fin D × Fin m → ABNBellLabel,
      (f (fun loc : A => P loc.1) * g (fun loc : B => P loc.1)) * (blockBellWeight δ P) ^ 2) =
    (∑ P : Fin D × Fin m → ABNBellLabel,
      f (fun loc : A => P loc.1) * (blockBellWeight δ P) ^ 2) *
    (∑ P : Fin D × Fin m → ABNBellLabel,
      g (fun loc : B => P loc.1) * (blockBellWeight δ P) ^ 2) := by
  rw [sum_blockBellWeight_sq_on_region δ A f, sum_blockBellWeight_sq_on_region δ B g]
  let hfg : ((A ∪ B : Finset (Fin D × Fin m)) → ABNBellLabel) → ℝ := fun pq =>
    f (fun loc : A => pq ⟨loc.1, Finset.mem_union_left B loc.2⟩) *
      g (fun loc : B => pq ⟨loc.1, Finset.mem_union_right A loc.2⟩)
  have hlhs := sum_blockBellWeight_sq_on_region δ (A ∪ B) hfg
  rw [hlhs]
  let eAB : ((A ∪ B : Finset (Fin D × Fin m)) → ABNBellLabel) ≃
      (A → ABNBellLabel) × (B → ABNBellLabel) :=
    { toFun := fun pq =>
        (fun loc => pq ⟨loc.1, Finset.mem_union_left B loc.2⟩,
         fun loc => pq ⟨loc.1, Finset.mem_union_right A loc.2⟩)
      invFun := fun fg loc =>
        if hA : loc.1 ∈ A then fg.1 ⟨loc.1, hA⟩
        else fg.2 ⟨loc.1, by
          rcases Finset.mem_union.mp loc.2 with h1 | h2
          · exact absurd h1 hA
          · exact h2⟩
      left_inv := fun pq => by
        funext ⟨loc, hloc⟩
        by_cases hA : loc ∈ A <;> simp [hA]
      right_inv := fun ⟨p, q⟩ => by
        apply Prod.ext
        · funext ⟨loc, hA⟩; simp [hA]
        · funext ⟨loc, hB⟩
          have hnA : loc ∉ A := Finset.disjoint_right.mp hdisj hB
          simp [hnA] }
  rw [← Equiv.sum_comp eAB.symm, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hf_eq : (fun loc : A => eAB.symm (p, q) ⟨loc.1, Finset.mem_union_left B loc.2⟩) = p := by
    funext ⟨loc, hA⟩; simp [eAB, hA]
  have hg_eq : (fun loc : B => eAB.symm (p, q) ⟨loc.1, Finset.mem_union_right A loc.2⟩) = q := by
    funext ⟨loc, hB⟩
    have hnA : loc ∉ A := Finset.disjoint_right.mp hdisj hB
    simp [eAB, hnA]
  have hprod_eq :
      (∏ loc : (A ∪ B : Finset (Fin D × Fin m)), singleBellProb δ (eAB.symm (p, q) loc)) =
      (∏ loc : A, singleBellProb δ (p loc)) * (∏ loc : B, singleBellProb δ (q loc)) := by
    let g_loc : Fin D × Fin m → ℝ := fun loc =>
      singleBellProb δ
        (if hA : loc ∈ A then p ⟨loc, hA⟩
         else if hB : loc ∈ B then q ⟨loc, hB⟩ else .bI)
    have hAB : (∏ loc : (A ∪ B : Finset (Fin D × Fin m)),
        singleBellProb δ (eAB.symm (p, q) loc)) = ∏ loc ∈ A ∪ B, g_loc loc := by
      rw [← Finset.prod_attach (A ∪ B)]
      change (∏ loc ∈ (A ∪ B).attach, singleBellProb δ (eAB.symm (p, q) loc)) =
        ∏ loc ∈ (A ∪ B).attach, g_loc loc.1
      refine Finset.prod_congr rfl fun ⟨loc, hloc⟩ _ => ?_
      dsimp [g_loc]
      by_cases hA : loc ∈ A
      · simp [eAB, hA]
      · have hB : loc ∈ B := by
          rcases Finset.mem_union.mp hloc with h1 | h2
          · exact absurd h1 hA
          · exact h2
        simp [eAB, hA, hB]
    have hA_eq : (∏ loc : A, singleBellProb δ (p loc)) = ∏ loc ∈ A, g_loc loc := by
      rw [← Finset.prod_attach A]
      change (∏ loc ∈ A.attach, singleBellProb δ (p loc)) = ∏ loc ∈ A.attach, g_loc loc.1
      refine Finset.prod_congr rfl fun ⟨loc, hA⟩ _ => by simp [g_loc, hA]
    have hB_eq : (∏ loc : B, singleBellProb δ (q loc)) = ∏ loc ∈ B, g_loc loc := by
      rw [← Finset.prod_attach B]
      change (∏ loc ∈ B.attach, singleBellProb δ (q loc)) = ∏ loc ∈ B.attach, g_loc loc.1
      refine Finset.prod_congr rfl fun ⟨loc, hB⟩ _ => ?_
      have hnA : loc ∉ A := Finset.disjoint_right.mp hdisj hB
      simp [g_loc, hnA, hB]
    rw [hAB, hA_eq, hB_eq, Finset.prod_union hdisj]
  dsimp [hfg]
  rw [hf_eq, hg_eq]
  change f p * g q *
      (∏ loc : (A ∪ B : Finset (Fin D × Fin m)), singleBellProb δ (eAB.symm (p, q) loc)) =
    (f p * ∏ loc : A, singleBellProb δ (p loc)) * (g q * ∏ loc : B, singleBellProb δ (q loc))
  rw [hprod_eq]
  ring

/-- **Product-Measure Bound for Pairwise-Disjoint Region Events:**
Let `I : Finset ι`, `S : ι → Finset (Fin D × Fin m)` be pairwise disjoint on `I`, and for each
`i ∈ I`, `E i : (Fin D × Fin m → ABNBellLabel) → Prop` depend only on `P|_{S i}` with probability
`≤ B i`. Then `Pr[∀ i ∈ I, E i P] ≤ ∏ i ∈ I, B i`. -/
theorem prob_all_disjoint_finset_le {ι : Type*} [DecidableEq ι] {m D : ℕ} (δ : ℝ)
    (I : Finset ι) (S : ι → Finset (Fin D × Fin m))
    (E : ι → (Fin D × Fin m → ABNBellLabel) → Prop) [∀ i P, Decidable (E i P)]
    (B : ι → ℝ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j))
    (hdep : ∀ i ∈ I, ∀ P₁ P₂ : Fin D × Fin m → ABNBellLabel,
      (∀ loc ∈ S i, P₁ loc = P₂ loc) → (E i P₁ ↔ E i P₂))
    (hB : ∀ i ∈ I,
      (∑ P : Fin D × Fin m → ABNBellLabel,
        if E i P then (blockBellWeight δ P) ^ 2 else 0) ≤ B i) :
    (∑ P : Fin D × Fin m → ABNBellLabel,
      if ∀ i ∈ I, E i P then (blockBellWeight δ P) ^ 2 else 0) ≤
    ∏ i ∈ I, B i := by
  induction I using Finset.induction_on with
  | empty =>
      simp [sum_blockBellWeight_sq]
  | @insert i₀ s hnot ih =>
      let U : Finset (Fin D × Fin m) := s.biUnion S
      have hdisj_i₀_U : Disjoint (S i₀) U := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj i₀ (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun h => hnot (h ▸ hj))
      let extA : (S i₀ → ABNBellLabel) → (Fin D × Fin m → ABNBellLabel) :=
        fun p loc => if h : loc ∈ S i₀ then p ⟨loc, h⟩ else .bI
      let extU : (U → ABNBellLabel) → (Fin D × Fin m → ABNBellLabel) :=
        fun q loc => if h : loc ∈ U then q ⟨loc, h⟩ else .bI
      let fA : (S i₀ → ABNBellLabel) → ℝ := fun p => if E i₀ (extA p) then 1 else 0
      let fU : (U → ABNBellLabel) → ℝ := fun q => if ∀ j ∈ s, E j (extU q) then 1 else 0
      have hfA_eq : ∀ P : Fin D × Fin m → ABNBellLabel,
          fA (fun loc : S i₀ => P loc.1) = if E i₀ P then 1 else 0 := by
        intro P
        dsimp [fA]
        have hiff : E i₀ (extA (fun loc : S i₀ => P loc.1)) ↔ E i₀ P := by
          refine hdep i₀ (Finset.mem_insert_self _ _) _ _ fun loc hloc => ?_
          simp [extA, hloc]
        by_cases h : E i₀ P
        · have h' : E i₀ (extA (fun loc : S i₀ => P loc.1)) := hiff.mpr h
          simp [h, h']
        · have h' : ¬ E i₀ (extA (fun loc : S i₀ => P loc.1)) := fun hc => h (hiff.mp hc)
          simp [h, h']
      have hfU_eq : ∀ P : Fin D × Fin m → ABNBellLabel,
          fU (fun loc : U => P loc.1) = if ∀ j ∈ s, E j P then 1 else 0 := by
        intro P
        dsimp [fU]
        have hiff : (∀ j ∈ s, E j (extU (fun loc : U => P loc.1))) ↔ (∀ j ∈ s, E j P) := by
          refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
          · refine (hdep j (Finset.mem_insert_of_mem hj) _ P fun loc hloc => ?_).mp (h j hj)
            have hmU : loc ∈ U := Finset.mem_biUnion.mpr ⟨j, hj, hloc⟩
            simp [extU, hmU]
          · refine (hdep j (Finset.mem_insert_of_mem hj) _ P fun loc hloc => ?_).mpr (h j hj)
            have hmU : loc ∈ U := Finset.mem_biUnion.mpr ⟨j, hj, hloc⟩
            simp [extU, hmU]
        by_cases h : ∀ j ∈ s, E j P
        · have h' : ∀ j ∈ s, E j (extU (fun loc : U => P loc.1)) := hiff.mpr h
          split_ifs
          · rfl
        · have h' : ¬ (∀ j ∈ s, E j (extU (fun loc : U => P loc.1))) := fun hc => h (hiff.mp hc)
          split_ifs
          · rfl
      have hlhs :
          (∑ P : Fin D × Fin m → ABNBellLabel,
            if ∀ i ∈ insert i₀ s, E i P then (blockBellWeight δ P) ^ 2 else 0) =
          ∑ P : Fin D × Fin m → ABNBellLabel,
            (fA (fun loc : S i₀ => P loc.1) * fU (fun loc : U => P loc.1)) *
              (blockBellWeight δ P) ^ 2 := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [hfA_eq P, hfU_eq P]
        by_cases hins : ∀ i ∈ insert i₀ s, E i P
        · have h0 : E i₀ P := hins i₀ (Finset.mem_insert_self _ _)
          have hs : ∀ j ∈ s, E j P := fun j hj => hins j (Finset.mem_insert_of_mem hj)
          split_ifs
          · ring
        · split_ifs with h0 hs
          · exfalso
            apply hins
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | his
            · exact h0
            · exact hs i his
          · ring
          · ring
          · ring
      rw [hlhs, sum_blockBellWeight_sq_mul_disjoint δ hdisj_i₀_U fA fU, Finset.prod_insert hnot]
      have h1 : (∑ P, fA (fun loc : S i₀ => P loc.1) * (blockBellWeight δ P) ^ 2) =
          ∑ P, if E i₀ P then (blockBellWeight δ P) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun P _ => by rw [hfA_eq P]; split_ifs <;> ring
      have h2 : (∑ P, fU (fun loc : U => P loc.1) * (blockBellWeight δ P) ^ 2) =
          ∑ P, if ∀ j ∈ s, E j P then (blockBellWeight δ P) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun P _ => by rw [hfU_eq P]; split_ifs <;> ring
      rw [h1, h2]
      have hnn1 : 0 ≤ ∑ P, if E i₀ P then (blockBellWeight δ P) ^ 2 else 0 :=
        Finset.sum_nonneg fun P _ => by split_ifs; exact sq_nonneg _; exact le_refl 0
      have hnn2 : 0 ≤ ∑ P, if ∀ j ∈ s, E j P then (blockBellWeight δ P) ^ 2 else 0 :=
        Finset.sum_nonneg fun P _ => by split_ifs; exact sq_nonneg _; exact le_refl 0
      have hBi₀ : 0 ≤ B i₀ := hnn1.trans (hB i₀ (Finset.mem_insert_self _ _))
      have ih_val := ih
        (fun i hi j hj hne => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
        (fun i hi => hdep i (Finset.mem_insert_of_mem hi))
        (fun i hi => hB i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul (hB i₀ (Finset.mem_insert_self _ _)) ih_val hnn2 hBi₀

/-- Probability that at least `2` of `k` pairwise-disjoint region events occur is at most
`(k * (k - 1)) * q ^ 2` (in fact `C(k, 2) * q^2 ≤ k^2 * q^2`, and for ordered distinct pairs on
`Fin k` with `<` we get the sharp `(k * (k - 1) / 2) * q ^ 2`). -/
theorem prob_atLeastTwo_of_disjoint_le {k m D : ℕ} (δ : ℝ)
    (S : Fin k → Finset (Fin D × Fin m))
    (E : Fin k → (Fin D × Fin m → ABNBellLabel) → Prop) [∀ i P, Decidable (E i P)]
    {q : ℝ} (_hq : 0 ≤ q)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j))
    (hdep : ∀ (i : Fin k) (P₁ P₂ : Fin D × Fin m → ABNBellLabel),
      (∀ loc ∈ S i, P₁ loc = P₂ loc) → (E i P₁ ↔ E i P₂))
    (hB : ∀ i : Fin k,
      (∑ P : Fin D × Fin m → ABNBellLabel,
        if E i P then (blockBellWeight δ P) ^ 2 else 0) ≤ q) :
    (∑ P : Fin D × Fin m → ABNBellLabel,
      if 2 ≤ (Finset.univ.filter fun i : Fin k => E i P).card then
        (blockBellWeight δ P) ^ 2 else 0) ≤
    (((Finset.univ.filter fun ij : Fin k × Fin k => ij.1 < ij.2).card : ℕ) : ℝ) * q ^ 2 := by
  let Pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun ij => ij.1 < ij.2
  have hpt : ∀ P : Fin D × Fin m → ABNBellLabel,
      (if 2 ≤ (Finset.univ.filter fun i : Fin k => E i P).card then
        (blockBellWeight δ P) ^ 2 else 0) ≤
      ∑ ij ∈ Pairs, if (∀ i ∈ ({ij.1, ij.2} : Finset (Fin k)), E i P) then
        (blockBellWeight δ P) ^ 2 else 0 := by
    intro P
    set S_bad := Finset.univ.filter fun i : Fin k => E i P
    split_ifs with hcard
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S_bad.card)
      have haE : E a P := (Finset.mem_filter.mp ha).2
      have hbE : E b P := (Finset.mem_filter.mp hb).2
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hmem : (a, b) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        refine le_trans ?_
          (Finset.single_le_sum (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_refl 0) hmem)
        have hall : ∀ i ∈ ({a, b} : Finset (Fin k)), E i P := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | h2
          · exact haE
          · rw [Finset.mem_singleton.mp h2]; exact hbE
        split_ifs with h'
        · exact le_refl _
        · exact absurd hall h'
      · exact absurd rfl hab
      · have hmem : (b, a) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        refine le_trans ?_
          (Finset.single_le_sum (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_refl 0) hmem)
        have hall : ∀ i ∈ ({b, a} : Finset (Fin k)), E i P := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | h2
          · exact hbE
          · rw [Finset.mem_singleton.mp h2]; exact haE
        split_ifs with h'
        · exact le_refl _
        · exact absurd hall h'
    · exact Finset.sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_refl 0
  refine (Finset.sum_le_sum fun P _ => hpt P).trans ?_
  rw [Finset.sum_comm]
  have hpair_le : ∀ ij ∈ Pairs,
      (∑ P : Fin D × Fin m → ABNBellLabel,
        if ∀ i ∈ ({ij.1, ij.2} : Finset (Fin k)), E i P then
          (blockBellWeight δ P) ^ 2 else 0) ≤ q ^ 2 := by
    intro ij hij
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    have hne : ij.1 ≠ ij.2 := ne_of_lt hlt
    have hp := prob_all_disjoint_finset_le δ ({ij.1, ij.2} : Finset (Fin k)) S E (fun _ => q)
      (fun i _ j _ hij' => hdisj i j hij')
      (fun i _ => hdep i)
      (fun i _ => hB i)
    have hprod : (∏ _i ∈ ({ij.1, ij.2} : Finset (Fin k)), q) = q ^ 2 := by
      rw [Finset.prod_pair hne]; ring
    rw [hprod] at hp
    have hlhs_eq :
        (∑ P : Fin D × Fin m → ABNBellLabel,
          if ∀ i ∈ ({ij.1, ij.2} : Finset (Fin k)), E i P then
            (blockBellWeight δ P) ^ 2 else 0) =
        ∑ P : Fin D × Fin m → ABNBellLabel,
          @ite ℝ (∀ i ∈ ({ij.1, ij.2} : Finset (Fin k)), E i P)
            (Finset.decidableDforallFinset) ((blockBellWeight δ P) ^ 2) 0 := by
      refine Finset.sum_congr rfl fun P _ => by split_ifs <;> rfl
    rw [hlhs_eq]
    exact hp
  calc
    (∑ ij ∈ Pairs, ∑ P, if ∀ i ∈ ({ij.1, ij.2} : Finset (Fin k)), E i P then
        (blockBellWeight δ P) ^ 2 else 0)
      ≤ ∑ _ij ∈ Pairs, q ^ 2 := Finset.sum_le_sum hpair_le
    _ = (Pairs.card : ℝ) * q ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Majority-failure tail bound across `r` pairwise-disjoint independent events each of probability
`≤ p` (`0 ≤ p ≤ 1`): `Pr[r ≤ 2 * #{i : E i P}] ≤ (2 : ℝ) ^ r * p ^ ((r + 1) / 2)`. -/
theorem prob_majority_of_disjoint_le {r m D : ℕ} (δ : ℝ)
    (S : Fin r → Finset (Fin D × Fin m))
    (E : Fin r → (Fin D × Fin m → ABNBellLabel) → Prop) [∀ i P, Decidable (E i P)]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (S i) (S j))
    (hdep : ∀ (i : Fin r) (P₁ P₂ : Fin D × Fin m → ABNBellLabel),
      (∀ loc ∈ S i, P₁ loc = P₂ loc) → (E i P₁ ↔ E i P₂))
    (hB : ∀ i : Fin r,
      (∑ P : Fin D × Fin m → ABNBellLabel,
        if E i P then (blockBellWeight δ P) ^ 2 else 0) ≤ p) :
    (∑ P : Fin D × Fin m → ABNBellLabel,
      if r ≤ 2 * (Finset.univ.filter fun i : Fin r => E i P).card then
        (blockBellWeight δ P) ^ 2 else 0) ≤
    (2 : ℝ) ^ r * p ^ ((r + 1) / 2) := by
  let MajSets : Finset (Finset (Fin r)) := Finset.univ.filter fun T => (r + 1) / 2 ≤ T.card
  have hpt : ∀ P : Fin D × Fin m → ABNBellLabel,
      (if r ≤ 2 * (Finset.univ.filter fun i : Fin r => E i P).card then
        (blockBellWeight δ P) ^ 2 else 0) ≤
      ∑ T ∈ MajSets, if (∀ i ∈ T, E i P) then (blockBellWeight δ P) ^ 2 else 0 := by
    intro P
    set T₀ := Finset.univ.filter fun i : Fin r => E i P
    split_ifs with hmaj
    · have hm : T₀ ∈ MajSets := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        omega
      refine le_trans ?_
        (Finset.single_le_sum (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_refl 0) hm)
      have hall : ∀ i ∈ T₀, E i P := fun i hi => (Finset.mem_filter.mp hi).2
      split_ifs
      · exact le_refl _
    · exact Finset.sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_refl 0
  refine (Finset.sum_le_sum fun P _ => hpt P).trans ?_
  rw [Finset.sum_comm]
  have hT_le : ∀ T ∈ MajSets,
      (∑ P : Fin D × Fin m → ABNBellLabel,
        if ∀ i ∈ T, E i P then (blockBellWeight δ P) ^ 2 else 0) ≤ p ^ ((r + 1) / 2) := by
    intro T hT
    have hcard : (r + 1) / 2 ≤ T.card := (Finset.mem_filter.mp hT).2
    have hpT := prob_all_disjoint_finset_le δ T S E (fun _ => p)
      (fun i _ j _ hij => hdisj i j hij)
      (fun i _ => hdep i)
      (fun i _ => hB i)
    rw [Finset.prod_const] at hpT
    have hlhs_eq :
        (∑ P : Fin D × Fin m → ABNBellLabel,
          if ∀ i ∈ T, E i P then (blockBellWeight δ P) ^ 2 else 0) =
        ∑ P : Fin D × Fin m → ABNBellLabel,
          @ite ℝ (∀ i ∈ T, E i P) (Finset.decidableDforallFinset)
            ((blockBellWeight δ P) ^ 2) 0 := by
      refine Finset.sum_congr rfl fun P _ => by split_ifs <;> rfl
    rw [hlhs_eq]
    exact hpT.trans (pow_le_pow_of_le_one hp0 hp1 hcard)
  calc
    (∑ T ∈ MajSets, ∑ P, if ∀ i ∈ T, E i P then (blockBellWeight δ P) ^ 2 else 0)
      ≤ ∑ _T ∈ MajSets, p ^ ((r + 1) / 2) := Finset.sum_le_sum hT_le
    _ = (MajSets.card : ℝ) * p ^ ((r + 1) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ r * p ^ ((r + 1) / 2) := by
        have hcard_le : MajSets.card ≤ 2 ^ r := by
          calc MajSets.card ≤ (Finset.univ : Finset (Finset (Fin r))).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = 2 ^ r := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        have hcast : (MajSets.card : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hcard_le
        exact mul_le_mul_of_nonneg_right hcast (pow_nonneg hp0 _)

/-! ## 2. Bell-Expanded State Families (`abnBellFamilyVec`) and `IsKernelNormOneRescaled` Bounds -/

/-- General `ABN24` state `∑_P blockBellWeight δ P · |Φ_P⟩_bulk ⊗ |ψ_P⟩_out` on `ABNSystem n D`. -/
def abnBellFamilyVec {n D : ℕ} (δ : ℝ)
    (ψ : (Fin D × Fin n → ABNBellLabel) → (ABNOut n → ℂ)) : ABNVec n D :=
  fun x =>
    ∑ P : Fin D × Fin n → ABNBellLabel,
      ((blockBellWeight δ P : ℝ) : ℂ) * blockBulkBellVec P x.1 * ψ P x.2

/-- Exact Euclidean inner product of two Bell-expanded state families. -/
theorem dotProduct_abnBellFamilyVec {n D : ℕ} (δ : ℝ)
    (ψ₁ ψ₂ : (Fin D × Fin n → ABNBellLabel) → (ABNOut n → ℂ)) :
    star (abnBellFamilyVec δ ψ₁) ⬝ᵥ abnBellFamilyVec δ ψ₂ =
      ∑ P : Fin D × Fin n → ABNBellLabel,
        (((blockBellWeight δ P) ^ 2 : ℝ) : ℂ) * (star (ψ₁ P) ⬝ᵥ ψ₂ P) := by
  simp only [dotProduct, Pi.star_apply, abnBellFamilyVec]
  rw [Fintype.sum_prod_type]
  have hswap :
      (∑ b : ABNBulk n D, ∑ y : ABNOut n,
        star (∑ P, ((blockBellWeight δ P : ℝ) : ℂ) * blockBulkBellVec P b * ψ₁ P y) *
          (∑ Q, ((blockBellWeight δ Q : ℝ) : ℂ) * blockBulkBellVec Q b * ψ₂ Q y)) =
      ∑ P : Fin D × Fin n → ABNBellLabel,
        ∑ Q : Fin D × Fin n → ABNBellLabel,
          (star ((blockBellWeight δ P : ℝ) : ℂ) * ((blockBellWeight δ Q : ℝ) : ℂ)) *
          (∑ b : ABNBulk n D, star (blockBulkBellVec P b) * blockBulkBellVec Q b) *
          (∑ y : ABNOut n, star (ψ₁ P y) * ψ₂ Q y) := by
    calc
      (∑ b, ∑ y,
        star (∑ P, ((blockBellWeight δ P : ℝ) : ℂ) * blockBulkBellVec P b * ψ₁ P y) *
          (∑ Q, ((blockBellWeight δ Q : ℝ) : ℂ) * blockBulkBellVec Q b * ψ₂ Q y))
        = ∑ b, ∑ y, ∑ P, ∑ Q,
            (star ((blockBellWeight δ P : ℝ) : ℂ) * ((blockBellWeight δ Q : ℝ) : ℂ)) *
            (star (blockBulkBellVec P b) * blockBulkBellVec Q b) *
            (star (ψ₁ P y) * ψ₂ Q y) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q _ => ?_
          simp only [star_mul]
          ring
      _ = ∑ P, ∑ Q, ∑ b, ∑ y,
            (star ((blockBellWeight δ P : ℝ) : ℂ) * ((blockBellWeight δ Q : ℝ) : ℂ)) *
            (star (blockBulkBellVec P b) * blockBulkBellVec Q b) *
            (star (ψ₁ P y) * ψ₂ Q y) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc]
          rw [← Finset.sum_mul]
          ring
  rw [hswap]
  simp_rw [sum_star_blockBulkBellVec_mul]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_eq_single P]
  · simp only [↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  · intro Q _ hQP; simp [hQP.symm]
  · intro h; exact absurd (Finset.mem_univ P) h

/-- Exact `L²`-norm decomposition of the difference of two Bell-expanded state families. -/
theorem norm_sq_sub_abnBellFamilyVec {n D : ℕ} (δ : ℝ)
    (ψ₁ ψ₂ : (Fin D × Fin n → ABNBellLabel) → (ABNOut n → ℂ)) :
    (∑ x : ABNSystem n D, ‖(abnBellFamilyVec δ ψ₁ - abnBellFamilyVec δ ψ₂) x‖ ^ 2) =
      ∑ P : Fin D × Fin n → ABNBellLabel,
        (blockBellWeight δ P) ^ 2 * (∑ y : ABNOut n, ‖ψ₁ P y - ψ₂ P y‖ ^ 2) := by
  have hsub : abnBellFamilyVec δ ψ₁ - abnBellFamilyVec δ ψ₂ =
      abnBellFamilyVec δ (fun P y => ψ₁ P y - ψ₂ P y) := by
    funext x
    simp only [Pi.sub_apply, abnBellFamilyVec, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ => by ring
  rw [hsub]
  have hnorm_dot : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ),
      (∑ z : ι, ‖v z‖ ^ 2) = (star v ⬝ᵥ v).re := by
    intro ι _ v
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hnorm_dot, dotProduct_abnBellFamilyVec, Complex.re_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hnorm_dot (fun y => ψ₁ P y - ψ₂ P y)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem isUnitVec_abnBellFamilyVec {n D : ℕ} (δ : ℝ)
    {ψ : (Fin D × Fin n → ABNBellLabel) → (ABNOut n → ℂ)}
    (hψ : ∀ P, IsUnitVec (ψ P)) :
    IsUnitVec (abnBellFamilyVec δ ψ) := by
  unfold IsUnitVec
  have h0 : abnBellFamilyVec δ ψ = abnBellFamilyVec δ ψ - abnBellFamilyVec δ (fun _ _ => 0) := by
    funext x; simp [abnBellFamilyVec]
  rw [h0, norm_sq_sub_abnBellFamilyVec]
  have hpt : ∀ P, (∑ y : ABNOut n, ‖ψ P y - 0‖ ^ 2) = 1 := fun P => by
    have hu := hψ P
    unfold IsUnitVec at hu
    simpa [sub_zero] using hu
  simp_rw [hpt, mul_one]
  exact sum_blockBellWeight_sq n D δ

/-- Universal `abnRegionBellProj` expectation on any unit-fiber Bell-expanded state family. -/
theorem expVal_abnRegionBellProj_abnBellFamilyVec {n D : ℕ} (δ : ℝ)
    {ψ : (Fin D × Fin n → ABNBellLabel) → (ABNOut n → ℂ)}
    (hψ : ∀ P, IsUnitVec (ψ P))
    (A : Finset (Fin D × Fin n)) (P₀ : A → ABNBellLabel) :
    expVal (abnRegionBellProj A P₀) (abnBellFamilyVec δ ψ) =
      ((δ ^ 2) ^ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card) /
        (1 + 3 * δ ^ 2) ^ A.card := by
  have hfun : abnBellFamilyVec δ ψ =
      ∑ Q : Fin D × Fin n → ABNBellLabel,
        fun x : ABNSystem n D =>
          ((blockBellWeight δ Q : ℝ) : ℂ) * (blockBulkBellVec Q x.1 * ψ Q x.2) := by
    funext x
    simp only [abnBellFamilyVec, Finset.sum_apply, mul_assoc]
  have hmulVec :
      abnRegionBellProj A P₀ *ᵥ abnBellFamilyVec δ ψ =
        abnBellFamilyVec δ (fun Q y => if (∀ loc : A, Q loc.1 = P₀ loc) then ψ Q y else 0) := by
    funext x
    rw [hfun]
    have hlin : ∀ (S : Finset (Fin D × Fin n → ABNBellLabel))
        (g : (Fin D × Fin n → ABNBellLabel) → ABNVec n D),
        (abnRegionBellProj A P₀ *ᵥ ∑ Q ∈ S, g Q) x =
          ∑ Q ∈ S, (abnRegionBellProj A P₀ *ᵥ g Q) x := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp
      | @insert Q s hQ ih =>
          rw [Finset.sum_insert hQ, Matrix.mulVec_add, Pi.add_apply, ih, Finset.sum_insert hQ]
    rw [hlin]
    unfold abnBellFamilyVec
    refine Finset.sum_congr rfl fun Q _ => ?_
    have hsmul : (fun z : ABNSystem n D =>
        ((blockBellWeight δ Q : ℝ) : ℂ) * (blockBulkBellVec Q z.1 * ψ Q z.2)) =
        ((blockBellWeight δ Q : ℝ) : ℂ) •
          (fun z : ABNSystem n D => blockBulkBellVec Q z.1 * ψ Q z.2) := rfl
    rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abnRegionBellProj_mulVec_bulkTerm]
    dsimp only
    split_ifs
    · ring
    · ring
  unfold expVal
  rw [hmulVec, dotProduct_abnBellFamilyVec, Complex.re_sum]
  have hpt : ∀ P : Fin D × Fin n → ABNBellLabel,
      ((((blockBellWeight δ P) ^ 2 : ℝ) : ℂ) *
        (star (ψ P) ⬝ᵥ fun y => if ∀ loc : A, P loc.1 = P₀ loc then ψ P y else 0)).re =
      if ∀ loc : A, P loc.1 = P₀ loc then (blockBellWeight δ P) ^ 2 else 0 := by
    intro P
    split_ifs with hA
    · have hdot : (star (ψ P) ⬝ᵥ ψ P).re = 1 := by
        have hu := hψ P
        unfold IsUnitVec at hu
        have hre : (star (ψ P) ⬝ᵥ ψ P).re = ∑ y : ABNOut n, ‖ψ P y‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
        rw [hre, hu]
      have hfn : (fun y : ABNOut n => ψ P y) = ψ P := rfl
      rw [hfn]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hdot,
        mul_one]
    · have hfn : (fun _ : ABNOut n => (0 : ℂ)) = 0 := rfl
      rw [hfn, dotProduct_zero, mul_zero, Complex.zero_re]
  simp_rw [hpt]
  exact sum_blockBellWeight_sq_region A P₀ δ

/-- Universal `abnHLow` equality and `(8 / 9) ^ τ` bound across any two unit-fiber Bell-expanded
state families. -/
theorem expVal_abnHLow_abnBellFamilyVec {n D : ℕ} (δ : ℝ)
    {ψ₁ ψ₂ : (Fin D × Fin n → ABNBellLabel) → (ABNOut n → ℂ)}
    (hψ₁ : ∀ P, IsUnitVec (ψ₁ P)) (hψ₂ : ∀ P, IsUnitVec (ψ₂ P))
    (regions : List (Finset (Fin D × Fin n))) (τ : ℕ) :
    expVal (abnHLow regions τ) (abnBellFamilyVec δ ψ₁) =
      expVal (abnHLow regions τ) (abnBellFamilyVec δ ψ₂) ∧
    ((∀ A ∈ regions, 6 * δ ^ 2 * (A.card : ℝ) ≤ (τ : ℝ)) →
      0 ≤ expVal (abnHLow regions τ) (abnBellFamilyVec δ ψ₁) ∧
      expVal (abnHLow regions τ) (abnBellFamilyVec δ ψ₁) ≤ (8 / 9 : ℝ) ^ τ) := by
  have hreg_eq : ∀ A : Finset (Fin D × Fin n),
      expVal (abnRegionHighWeightProj A τ) (abnBellFamilyVec δ ψ₁) =
        expVal (abnRegionHighWeightProj A τ) (abnBellFamilyVec δ ψ₂) := by
    intro A
    unfold abnRegionHighWeightProj
    rw [expVal_sum, expVal_sum]
    refine Finset.sum_congr rfl fun P₀ _ => ?_
    split_ifs
    · rw [expVal_abnRegionBellProj_abnBellFamilyVec δ hψ₁,
          expVal_abnRegionBellProj_abnBellFamilyVec δ hψ₂]
    · simp [expVal]
  have heq_low : expVal (abnHLow regions τ) (abnBellFamilyVec δ ψ₁) =
      expVal (abnHLow regions τ) (abnBellFamilyVec δ ψ₂) := by
    unfold abnHLow
    split_ifs with hlen
    · simp [expVal]
    · rw [expVal_real_smul, expVal_real_smul, expVal_list_sum, expVal_list_sum,
        List.map_map, List.map_map]
      congr 1
      have hmap : regions.map
          ((fun M => expVal M (abnBellFamilyVec δ ψ₁)) ∘ fun A => abnRegionHighWeightProj A τ) =
        regions.map
          ((fun M => expVal M (abnBellFamilyVec δ ψ₂)) ∘ fun A => abnRegionHighWeightProj A τ) := by
        refine List.map_congr_left fun A _ => hreg_eq A
      rw [hmap]
  refine ⟨heq_low, fun hreg => ?_⟩
  have hA_bound : ∀ A : Finset (Fin D × Fin n),
      6 * δ ^ 2 * (A.card : ℝ) ≤ (τ : ℝ) →
      0 ≤ expVal (abnRegionHighWeightProj A τ) (abnBellFamilyVec δ ψ₁) ∧
      expVal (abnRegionHighWeightProj A τ) (abnBellFamilyVec δ ψ₁) ≤ (8 / 9 : ℝ) ^ τ := by
    intro A hA
    unfold abnRegionHighWeightProj
    rw [expVal_sum]
    have hpt : ∀ P₀ : A → ABNBellLabel,
        expVal (if τ ≤ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card then
            abnRegionBellProj A P₀ else 0) (abnBellFamilyVec δ ψ₁) =
        if τ ≤ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card then
          ((δ ^ 2) ^ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card) /
            (1 + 3 * δ ^ 2) ^ A.card
        else 0 := by
      intro P₀
      split_ifs
      · exact expVal_abnRegionBellProj_abnBellFamilyVec δ hψ₁ A P₀
      · simp [expVal]
    simp_rw [hpt]
    refine ⟨Finset.sum_nonneg fun P₀ _ => by split_ifs <;> positivity, ?_⟩
    have hle_tilt : ∀ P₀ : A → ABNBellLabel,
        (if τ ≤ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card then
          ((δ ^ 2) ^ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card) /
            (1 + 3 * δ ^ 2) ^ A.card
        else 0) ≤
        ((1 / 2 : ℝ) ^ τ / (1 + 3 * δ ^ 2) ^ A.card) *
          (2 * δ ^ 2) ^ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card := by
      intro P₀
      set w := (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card
      split_ifs with hτ
      · rw [mul_pow]
        have h2 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ τ * (2 : ℝ) ^ w := by
          have hpow : (2 : ℝ) ^ τ ≤ (2 : ℝ) ^ w := pow_le_pow_right₀ (by norm_num) hτ
          have hinv : (1 / 2 : ℝ) ^ τ * (2 : ℝ) ^ τ = 1 := by rw [← mul_pow]; norm_num
          calc (1 : ℝ) = (1 / 2 : ℝ) ^ τ * (2 : ℝ) ^ τ := hinv.symm
            _ ≤ (1 / 2 : ℝ) ^ τ * (2 : ℝ) ^ w := by gcongr
        have hbase : 0 ≤ (δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ A.card := by positivity
        calc (δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ A.card
            = 1 * ((δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ A.card) := (one_mul _).symm
          _ ≤ ((1 / 2 : ℝ) ^ τ * (2 : ℝ) ^ w) * ((δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ A.card) :=
              mul_le_mul_of_nonneg_right h2 hbase
          _ = ((1 / 2 : ℝ) ^ τ / (1 + 3 * δ ^ 2) ^ A.card) * (2 ^ w * (δ ^ 2) ^ w) := by ring
      · positivity
    refine (Finset.sum_le_sum fun P₀ _ => hle_tilt P₀).trans ?_
    rw [← Finset.mul_sum, sum_bell_pow_card (2 * δ ^ 2), Fintype.card_coe]
    have h16 : 1 + 3 * (2 * δ ^ 2) = 1 + 6 * δ ^ 2 := by ring
    rw [h16]
    have hratio_le : (1 + 6 * δ ^ 2) / (1 + 3 * δ ^ 2) ≤ Real.exp (3 * δ ^ 2) := by
      have hden : 0 < 1 + 3 * δ ^ 2 := by positivity
      have h1 : (1 + 6 * δ ^ 2) / (1 + 3 * δ ^ 2) ≤ 1 + 3 * δ ^ 2 := by
        rw [div_le_iff₀ hden]; nlinarith [sq_nonneg (δ ^ 2)]
      have h2 : 1 + 3 * δ ^ 2 ≤ Real.exp (3 * δ ^ 2) := by
        have := Real.add_one_le_exp (3 * δ ^ 2); linarith
      exact h1.trans h2
    have hpow_le : ((1 + 6 * δ ^ 2) ^ A.card) / ((1 + 3 * δ ^ 2) ^ A.card) ≤
        (16 / 9 : ℝ) ^ τ := by
      rw [← div_pow]
      have hnn : 0 ≤ (1 + 6 * δ ^ 2) / (1 + 3 * δ ^ 2) := by positivity
      calc ((1 + 6 * δ ^ 2) / (1 + 3 * δ ^ 2)) ^ A.card
          ≤ (Real.exp (3 * δ ^ 2)) ^ A.card := pow_le_pow_left₀ hnn hratio_le A.card
        _ = Real.exp ((A.card : ℝ) * (3 * δ ^ 2)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((τ : ℝ) * (1 / 2)) := by apply Real.exp_le_exp.mpr; linarith
        _ = (Real.exp (1 / 2)) ^ τ := by rw [Real.exp_nat_mul]
        _ ≤ (16 / 9 : ℝ) ^ τ :=
            pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_sixteen_ninths τ
    calc ((1 / 2 : ℝ) ^ τ / (1 + 3 * δ ^ 2) ^ A.card) * (1 + 6 * δ ^ 2) ^ A.card
        = (1 / 2 : ℝ) ^ τ * (((1 + 6 * δ ^ 2) ^ A.card) / ((1 + 3 * δ ^ 2) ^ A.card)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ τ * (16 / 9 : ℝ) ^ τ := by gcongr
      _ = (8 / 9 : ℝ) ^ τ := by rw [← mul_pow]; norm_num
  have hlist_gen : ∀ (L : List (Finset (Fin D × Fin n))),
      (∀ A ∈ L, 6 * δ ^ 2 * (A.card : ℝ) ≤ (τ : ℝ)) →
      0 ≤ (L.map (fun A =>
            expVal (abnRegionHighWeightProj A τ) (abnBellFamilyVec δ ψ₁))).sum ∧
      (L.map (fun A =>
        expVal (abnRegionHighWeightProj A τ) (abnBellFamilyVec δ ψ₁))).sum ≤
        (L.length : ℝ) * (8 / 9 : ℝ) ^ τ := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons A As ih =>
        intro hL
        have hA := hA_bound A (hL A List.mem_cons_self)
        have ih' := ih (fun C hC => hL C (List.mem_cons_of_mem A hC))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        refine ⟨by linarith [hA.1, ih'.1], by linarith [hA.2, ih'.2]⟩
  unfold abnHLow
  split_ifs with hlen
  · have hz : expVal (0 : ABNMat n D) (abnBellFamilyVec δ ψ₁) = 0 := by simp [expVal]
    rw [hz]
    exact ⟨le_refl 0, by positivity⟩
  · rw [expVal_real_smul, expVal_list_sum, List.map_map]
    have hpos_len : (0 : ℝ) < (regions.length : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hlen
    have hlist := hlist_gen regions hreg
    refine ⟨mul_nonneg (by positivity) hlist.1, ?_⟩
    calc (1 / (regions.length : ℝ)) *
          (regions.map (fun A =>
            expVal (abnRegionHighWeightProj A τ) (abnBellFamilyVec δ ψ₁))).sum
        ≤ (1 / (regions.length : ℝ)) * ((regions.length : ℝ) * (8 / 9 : ℝ) ^ τ) :=
          mul_le_mul_of_nonneg_left hlist.2 (by positivity)
      _ = (8 / 9 : ℝ) ^ τ := by field_simp [hpos_len.ne']

/-- Exact Bell-channel expectation decomposition for any lifted output-column diagonal observable
`I_bulk ⊗ diag(d)`. -/
theorem expVal_outDiagonal_abnBellFamilyVec {n D : ℕ} (δ : ℝ)
    (d : ABNOut n → ℂ)
    (ψ : (Fin D × Fin n → ABNBellLabel) → (ABNOut n → ℂ)) :
    expVal (Matrix.diagonal (fun x : ABNSystem n D => d x.2)) (abnBellFamilyVec δ ψ) =
      ∑ P : Fin D × Fin n → ABNBellLabel,
        (blockBellWeight δ P) ^ 2 * expVal (Matrix.diagonal d) (ψ P) := by
  have hmul :
      Matrix.diagonal (fun x : ABNSystem n D => d x.2) *ᵥ abnBellFamilyVec δ ψ =
        abnBellFamilyVec δ (fun P y => d y * ψ P y) := by
    funext x
    simp only [Matrix.mulVec_diagonal, abnBellFamilyVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => by ring
  unfold expVal
  rw [hmul, dotProduct_abnBellFamilyVec, Complex.re_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hd : Matrix.diagonal d *ᵥ ψ P = fun y => d y * ψ P y := by
    funext y; simp [Matrix.mulVec_diagonal]
  rw [hd]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem star_dotProduct_mulVec_adj {ι : Type} [Fintype ι]
    (M : Matrix ι ι ℂ) (u w : ι → ℂ) :
    star (star u ⬝ᵥ (M *ᵥ w)) = star w ⬝ᵥ (Mᴴ *ᵥ u) := by
  have h1 : star u ⬝ᵥ (M *ᵥ w) = (star u ᵥ* M) ⬝ᵥ w := Matrix.dotProduct_mulVec (star u) M w
  have h2 : star (star u ᵥ* M) = Mᴴ *ᵥ u := by
    rw [Matrix.star_vecMul, star_star]
  have h3 : ∀ (a b : ι → ℂ), star (a ⬝ᵥ b) = star b ⬝ᵥ star a := by
    intro a b
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, mul_comm]
  rw [h1, h3, h2]

/-- Elementary Cauchy–Schwarz / variational proof that a Hermitian PSD matrix `A` (`Aᴴ = A`,
`∀ ψ, 0 ≤ expVal A ψ`) has `expVal A Φ = 0 → A *ᵥ Φ = 0`. -/
theorem mulVec_eq_zero_of_hermitian_psd_expVal_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hHerm : Aᴴ = A) (hPSD : ∀ ψ : ι → ℂ, 0 ≤ expVal A ψ)
    {Φ : ι → ℂ} (h0 : expVal A Φ = 0) :
    A *ᵥ Φ = 0 := by
  set v := A *ᵥ Φ
  have hS_eq : (star v ⬝ᵥ (A *ᵥ Φ)).re = ∑ x : ι, ‖v x‖ ^ 2 := by
    change (star v ⬝ᵥ v).re = ∑ x : ι, ‖v x‖ ^ 2
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (∑ x : ι, ‖v x‖ ^ 2) + t ^ 2 * expVal A v := by
    intro t
    have hpt := hPSD (Φ + (t : ℂ) • v)
    have hexp : expVal A (Φ + (t : ℂ) • v) =
        expVal A Φ + 2 * t * (star v ⬝ᵥ (A *ᵥ Φ)).re + t ^ 2 * expVal A v := by
      unfold expVal
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul,
        add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul]
      have hsym : (star Φ ⬝ᵥ (A *ᵥ v)).re = (star v ⬝ᵥ (A *ᵥ Φ)).re := by
        have h1 := star_dotProduct_mulVec_adj A Φ v
        rw [hHerm] at h1
        have hre := congrArg Complex.re h1
        simpa using hre
      simp only [Complex.add_re, Complex.star_def, Complex.conj_ofReal,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hsym]
      ring
    rw [hexp, h0, zero_add, hS_eq] at hpt
    exact hpt
  have hsum_zero : (∑ x : ι, ‖v x‖ ^ 2) = 0 := by
    by_contra hne
    have hpos : 0 < ∑ x : ι, ‖v x‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => sq_nonneg _) (Ne.symm hne)
    set S := ∑ x : ι, ‖v x‖ ^ 2
    set E := expVal A v
    have hE_nn : 0 ≤ E := hPSD v
    let t₀ : ℝ := -S / (E + 1)
    have hden_pos : 0 < E + 1 := by linarith
    have hq := hquad t₀
    have hlt : 2 * t₀ * S + t₀ ^ 2 * E < 0 := by
      dsimp [t₀]
      have hcalc : 2 * (-S / (E + 1)) * S + (-S / (E + 1)) ^ 2 * E =
          -(S ^ 2 * (E + 2)) / (E + 1) ^ 2 := by
        field_simp [hden_pos.ne']
        ring
      rw [hcalc]
      apply div_neg_of_neg_of_pos
      · have hS2 : 0 < S ^ 2 := sq_pos_of_pos hpos
        nlinarith
      · positivity
    linarith
  funext x
  have hx0 : ‖v x‖ ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum (fun y _ => sq_nonneg ‖v y‖) (Finset.mem_univ x)).trans hsum_zero.le)
      (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)

/-- **4-Line Kernel-Difference Bound for `IsKernelNormOneRescaled` Checks:**
For any `Hresc` with `IsKernelNormOneRescaled H Hresc` and any `Ψ_ker` with `H *ᵥ Ψ_ker = 0`,
`expVal Hresc Ψ ≤ ∑ x, ‖(Ψ - Ψ_ker) x‖ ^ 2`. -/
theorem expVal_le_norm_sub_sq_of_isKernelNormOneRescaled {ι : Type} [Fintype ι]
    {H Hresc : Matrix ι ι ℂ} (hResc : IsKernelNormOneRescaled H Hresc)
    (Ψ : ι → ℂ) {Ψ_ker : ι → ℂ} (hker : H *ᵥ Ψ_ker = 0) :
    expVal Hresc Ψ ≤ ∑ x : ι, ‖(Ψ - Ψ_ker) x‖ ^ 2 := by
  rcases hResc with ⟨hHerm, hBnd, hKerIff⟩
  have hk' : Hresc *ᵥ Ψ_ker = 0 := (hKerIff Ψ_ker).mp hker
  have heq : expVal Hresc (Ψ - Ψ_ker) = expVal Hresc Ψ := by
    unfold expVal
    rw [Matrix.mulVec_sub, hk', sub_zero, star_sub, sub_dotProduct]
    have hcross : star Ψ_ker ⬝ᵥ (Hresc *ᵥ Ψ) = 0 := by
      have h1 := star_dotProduct_mulVec_adj Hresc Ψ_ker Ψ
      rw [hHerm, hk', dotProduct_zero] at h1
      exact star_eq_zero.mp h1
    rw [hcross, sub_zero]
  rw [← heq]
  exact (hBnd (Ψ - Ψ_ker)).2

/-! ## 3. `abnBellProj` Algebra, Self-Rescaling, `abnCustomPEPSVec`, and Injective-PEPS Kernel -/

private theorem if_pos {c : Prop} [Decidable c] {α : Sort*} {t e : α} (hc : c) :
    (if c then t else e) = t := by
  simp [hc]

private theorem if_neg {c : Prop} [Decidable c] {α : Sort*} {t e : α} (hnc : ¬ c) :
    (if c then t else e) = e := by
  simp [hnc]

private theorem dif_pos {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬ c → α} (hc : c) :
    dite c t e = t hc := by
  simp [hc]

private theorem dif_neg {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬ c → α} (hnc : ¬ c) :
    dite c t e = e hnc := by
  simp [hnc]

private theorem sum_univ_of_injective_support {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (f : β → ℂ)
    (hsupp : ∀ z : β, f z ≠ 0 → ∃ a : α, g a = z) :
    (∑ z : β, f z) = ∑ a : α, f (g a) := by
  have hsub : (∑ z : β, f z) = ∑ z ∈ Finset.univ.image g, f z := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hnot => ?_
    by_contra hne
    rcases hsupp z hne with ⟨a, rfl⟩
    exact hnot (Finset.mem_image_of_mem g (Finset.mem_univ a))
  rw [hsub, Finset.sum_image fun a₁ _ a₂ _ h => hg h]

/-- Orthogonality and idempotence of local shifted-EPR Bell projectors at the same `(ℓ, j)`. -/
theorem abnBellProj_mul_same {n D : ℕ} (ℓ : Fin D) (j : Fin n) (p q : ABNBellLabel) :
    (abnBellProj ℓ j p : ABNMat n D) * abnBellProj ℓ j q =
      if p = q then abnBellProj ℓ j p else 0 := by
  ext x y
  unfold abnBellProj
  simp only [Matrix.mul_apply, Matrix.of_apply]
  by_cases hxy : x.2 = y.2 ∧
      ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2), (ℓ', j') ≠ (ℓ, j) → x.1 (ℓ', j', h) = y.1 (ℓ', j', h)
  · rcases hxy with ⟨hy_eq, hb_eq⟩
    let mkZ : Fin 2 × Fin 2 → ABNSystem n D := fun ab =>
      (fun t =>
        if (t.1, t.2.1) = (ℓ, j) then
          if t.2.2 = 0 then ab.1 else ab.2
        else x.1 t,
       x.2)
    have hsum_collapse :
        (∑ z : ABNSystem n D,
          (if x.2 = z.2 ∧ ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
              (ℓ', j') ≠ (ℓ, j) → x.1 (ℓ', j', h) = z.1 (ℓ', j', h) then
            p.vec (x.1 (ℓ, j, 0), x.1 (ℓ, j, 1)) * star (p.vec (z.1 (ℓ, j, 0), z.1 (ℓ, j, 1)))
          else 0) *
          (if z.2 = y.2 ∧ ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
              (ℓ', j') ≠ (ℓ, j) → z.1 (ℓ', j', h) = y.1 (ℓ', j', h) then
            q.vec (z.1 (ℓ, j, 0), z.1 (ℓ, j, 1)) * star (q.vec (y.1 (ℓ, j, 0), y.1 (ℓ, j, 1)))
          else 0)) =
        ∑ ab : Fin 2 × Fin 2,
          (p.vec (x.1 (ℓ, j, 0), x.1 (ℓ, j, 1)) * star (p.vec ab)) *
            (q.vec ab * star (q.vec (y.1 (ℓ, j, 0), y.1 (ℓ, j, 1)))) := by
      rw [sum_univ_of_injective_support (g := mkZ)]
      · refine Finset.sum_congr rfl fun ab _ => ?_
        have h1 : x.2 = (mkZ ab).2 ∧ ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
            (ℓ', j') ≠ (ℓ, j) → x.1 (ℓ', j', h) = (mkZ ab).1 (ℓ', j', h) := by
          refine ⟨rfl, fun ℓ' j' h hne => ?_⟩
          dsimp [mkZ]; simp [hne]
        have h2 : (mkZ ab).2 = y.2 ∧ ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
            (ℓ', j') ≠ (ℓ, j) → (mkZ ab).1 (ℓ', j', h) = y.1 (ℓ', j', h) := by
          refine ⟨hy_eq, fun ℓ' j' h hne => ?_⟩
          dsimp [mkZ]; simp [hne, hb_eq ℓ' j' h hne]
        have hab0 : (mkZ ab).1 (ℓ, j, 0) = ab.1 := by dsimp [mkZ]; simp
        have hab1 : (mkZ ab).1 (ℓ, j, 1) = ab.2 := by dsimp [mkZ]; simp
        rw [if_pos h1, if_pos h2, hab0, hab1]
      · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
        have h0 := congrFun (congrArg Prod.fst heq) (ℓ, j, 0)
        have h1 := congrFun (congrArg Prod.fst heq) (ℓ, j, 1)
        simp [mkZ] at h0 h1
        exact Prod.ext h0 h1
      · intro z hne
        have hxz : x.2 = z.2 ∧ ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
            (ℓ', j') ≠ (ℓ, j) → x.1 (ℓ', j', h) = z.1 (ℓ', j', h) := by
          by_contra hc
          rw [if_neg hc, zero_mul] at hne
          exact hne rfl
        refine ⟨(z.1 (ℓ, j, 0), z.1 (ℓ, j, 1)), ?_⟩
        apply Prod.ext
        · funext ⟨l, w, h⟩
          dsimp [mkZ]
          by_cases hlw : (l, w) = (ℓ, j)
          · rcases Prod.mk.inj hlw with ⟨rfl, rfl⟩
            simp only [↓reduceIte]
            fin_cases h <;> rfl
          · simp only [hlw, ↓reduceIte]
            exact hxz.2 l w h hlw
        · exact hxz.1
    rw [hsum_collapse]
    have hfactor :
        (∑ ab : Fin 2 × Fin 2,
          (p.vec (x.1 (ℓ, j, 0), x.1 (ℓ, j, 1)) * star (p.vec ab)) *
            (q.vec ab * star (q.vec (y.1 (ℓ, j, 0), y.1 (ℓ, j, 1))))) =
        (p.vec (x.1 (ℓ, j, 0), x.1 (ℓ, j, 1)) * star (q.vec (y.1 (ℓ, j, 0), y.1 (ℓ, j, 1)))) *
          (∑ ab : Fin 2 × Fin 2, star (p.vec ab) * q.vec ab) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => by ring
    rw [hfactor, ABNBellLabel.sum_star_vec_mul_vec]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, mul_one, Matrix.of_apply]
      rw [if_pos ⟨hy_eq, hb_eq⟩]
    · simp [hpq]
  · have hzero : ∀ z : ABNSystem n D,
        (if x.2 = z.2 ∧ ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
            (ℓ', j') ≠ (ℓ, j) → x.1 (ℓ', j', h) = z.1 (ℓ', j', h) then
          p.vec (x.1 (ℓ, j, 0), x.1 (ℓ, j, 1)) * star (p.vec (z.1 (ℓ, j, 0), z.1 (ℓ, j, 1)))
        else 0) *
        (if z.2 = y.2 ∧ ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
            (ℓ', j') ≠ (ℓ, j) → z.1 (ℓ', j', h) = y.1 (ℓ', j', h) then
          q.vec (z.1 (ℓ, j, 0), z.1 (ℓ, j, 1)) * star (q.vec (y.1 (ℓ, j, 0), y.1 (ℓ, j, 1)))
        else 0) = 0 := by
      intro z
      by_cases h1 : x.2 = z.2 ∧ ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
          (ℓ', j') ≠ (ℓ, j) → x.1 (ℓ', j', h) = z.1 (ℓ', j', h)
      · have h2 : ¬ (z.2 = y.2 ∧ ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
            (ℓ', j') ≠ (ℓ, j) → z.1 (ℓ', j', h) = y.1 (ℓ', j', h)) := by
          intro hc
          exact hxy ⟨h1.1.trans hc.1, fun ℓ' j' h hne => (h1.2 ℓ' j' h hne).trans (hc.2 ℓ' j' h hne)⟩
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    simp_rw [hzero, Finset.sum_const_zero]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, Matrix.of_apply, if_neg hxy]
    · simp [hpq]

/-- Completeness `∑_p |Φ_p⟩⟨Φ_p| = 1` of the four shifted-EPR Bell projectors at `(ℓ, j)`. -/
theorem sum_abnBellProj_eq_one {n D : ℕ} (ℓ : Fin D) (j : Fin n) :
    (abnBellProj ℓ j .bI : ABNMat n D) +
      (abnBellProj ℓ j .bX + abnBellProj ℓ j .bXZ + abnBellProj ℓ j .bZ) = 1 := by
  have hsum : (abnBellProj ℓ j .bI : ABNMat n D) +
      (abnBellProj ℓ j .bX + abnBellProj ℓ j .bXZ + abnBellProj ℓ j .bZ) =
      ∑ p : ABNBellLabel, abnBellProj ℓ j p := by
    have huniv : (Finset.univ : Finset ABNBellLabel) = {.bI, .bX, .bXZ, .bZ} := rfl
    rw [huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    abel
  rw [hsum]
  ext x y
  simp only [Matrix.sum_apply, abnBellProj, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x.2 = y.2 ∧
      ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2), (ℓ', j') ≠ (ℓ, j) → x.1 (ℓ', j', h) = y.1 (ℓ', j', h)
  · simp_rw [if_pos hxy]
    rw [ABNBellLabel.sum_vec_mul_star_vec]
    by_cases heq : (x.1 (ℓ, j, 0), x.1 (ℓ, j, 1)) = (y.1 (ℓ, j, 0), y.1 (ℓ, j, 1))
    · rw [if_pos heq]
      have hx_eq_y : x = y := by
        apply Prod.ext
        · funext ⟨l, w, h⟩
          by_cases hlw : (l, w) = (ℓ, j)
          · rcases Prod.mk.inj hlw with ⟨rfl, rfl⟩
            fin_cases h
            · exact (Prod.mk.inj heq).1
            · exact (Prod.mk.inj heq).2
          · exact hxy.2 l w h hlw
        · exact hxy.1
      rw [if_pos hx_eq_y]
    · rw [if_neg heq]
      have hne : x ≠ y := by
        intro h; subst h; exact heq rfl
      rw [if_neg hne]
  · simp_rw [if_neg hxy, Finset.sum_const_zero]
    have hne : x ≠ y := by
      intro h; subst h
      exact hxy ⟨rfl, fun _ _ _ _ => rfl⟩
    rw [if_neg hne]

/-- Explicit inverse `δ⁻¹ |Φ_I⟩⟨Φ_I| + ∑_{p ≠ I} |Φ_p⟩⟨Φ_p|` of `abnLambda ℓ j δ` when `δ ≠ 0`. -/
def abnLambdaInv {n D : ℕ} (ℓ : Fin D) (j : Fin n) (δ : ℝ) : ABNMat n D :=
  ((δ⁻¹ : ℝ) : ℂ) • abnBellProj ℓ j .bI +
    (abnBellProj ℓ j .bX + abnBellProj ℓ j .bXZ + abnBellProj ℓ j .bZ)

private theorem ortho_proj_smul_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℂ) (c₁ c₂ : ℂ)
    (hP2 : P * P = P) (hPQ : P * Q = 0) (hQP : Q * P = 0) (hQ2 : Q * Q = Q) :
    (c₁ • P + Q) * (c₂ • P + Q) = (c₁ * c₂) • P + Q := by
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hP2,
    smul_mul_assoc, hPQ, smul_zero, mul_smul_comm, hQP, smul_zero, hQ2, add_zero, zero_add]

private theorem one_sub_idem {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hIdem : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  calc (1 - P) * (1 - P) = (1 - P) * 1 - (1 - P) * P := mul_sub _ _ _
    _ = 1 - P - (1 * P - P * P) := by rw [mul_one, sub_mul]
    _ = 1 - P := by rw [one_mul, hIdem, sub_self, sub_zero]

theorem abnLambdaInv_mul_abnLambda {n D : ℕ} (ℓ : Fin D) (j : Fin n) {δ : ℝ} (hδ : δ ≠ 0) :
    (abnLambdaInv ℓ j δ : ABNMat n D) * abnLambda ℓ j δ = 1 := by
  let P_I : ABNMat n D := abnBellProj ℓ j .bI
  let Q : ABNMat n D := abnBellProj ℓ j .bX + abnBellProj ℓ j .bXZ + abnBellProj ℓ j .bZ
  have h1 : P_I + Q = 1 := sum_abnBellProj_eq_one ℓ j
  have hQ_eq : Q = 1 - P_I := eq_sub_of_add_eq' h1
  have hPI2 : P_I * P_I = P_I := by dsimp [P_I]; rw [abnBellProj_mul_same]; simp
  have hPI_Q : P_I * Q = 0 := by rw [hQ_eq, mul_sub, mul_one, hPI2, sub_self]
  have hQ_PI : Q * P_I = 0 := by rw [hQ_eq, sub_mul, one_mul, hPI2, sub_self]
  have hQ2 : Q * Q = Q := by rw [hQ_eq]; exact one_sub_idem hPI2
  change (((δ⁻¹ : ℝ) : ℂ) • P_I + Q) * ((δ : ℂ) • P_I + Q) = 1
  rw [ortho_proj_smul_mul P_I Q _ _ hPI2 hPI_Q hQ_PI hQ2]
  have hd : ((δ⁻¹ : ℝ) : ℂ) * (δ : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hδ
  rw [hd, one_smul]
  exact h1

/-- `abnLambda ℓ j δ` is strictly injective on `ABNVec n D` whenever `δ ≠ 0`. -/
theorem abnLambda_mulVec_eq_zero_iff {n D : ℕ} (ℓ : Fin D) (j : Fin n) {δ : ℝ} (hδ : δ ≠ 0)
    (v : ABNVec n D) :
    abnLambda ℓ j δ *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, Matrix.mulVec_zero]⟩
  calc v = (1 : ABNMat n D) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (abnLambdaInv ℓ j δ * abnLambda ℓ j δ) *ᵥ v := by rw [abnLambdaInv_mul_abnLambda ℓ j hδ]
    _ = abnLambdaInv ℓ j δ *ᵥ (abnLambda ℓ j δ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h, Matrix.mulVec_zero]

/-- Contraction `L²`-bound `‖abnLambda ℓ j δ *ᵥ v‖² ≤ ‖v‖²` whenever `0 ≤ δ ≤ 1`. -/
theorem norm_sq_abnLambda_mulVec_le {n D : ℕ} (ℓ : Fin D) (j : Fin n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (v : ABNVec n D) :
    (∑ x : ABNSystem n D, ‖(abnLambda ℓ j δ *ᵥ v) x‖ ^ 2) ≤ ∑ x : ABNSystem n D, ‖v x‖ ^ 2 := by
  let P_I : ABNMat n D := abnBellProj ℓ j .bI
  let Q : ABNMat n D := abnBellProj ℓ j .bX + abnBellProj ℓ j .bXZ + abnBellProj ℓ j .bZ
  have h1 : P_I + Q = 1 := sum_abnBellProj_eq_one ℓ j
  have hQ_eq : Q = 1 - P_I := eq_sub_of_add_eq' h1
  have hPI2 : P_I * P_I = P_I := by dsimp [P_I]; rw [abnBellProj_mul_same]; simp
  have hPI_herm : P_Iᴴ = P_I := conjTranspose_abnBellProj ℓ j .bI
  have hPI_Q : P_I * Q = 0 := by rw [hQ_eq, mul_sub, mul_one, hPI2, sub_self]
  have hQ_PI : Q * P_I = 0 := by rw [hQ_eq, sub_mul, one_mul, hPI2, sub_self]
  have hQ2 : Q * Q = Q := by rw [hQ_eq]; exact one_sub_idem hPI2
  have hΛ_sq : (abnLambda ℓ j δ)ᴴ * abnLambda ℓ j δ =
      (1 : ABNMat n D) - ((1 - δ ^ 2 : ℝ) : ℂ) • (P_Iᴴ * P_I) := by
    rw [conjTranspose_abnLambda, hPI_herm, hPI2]
    change ((δ : ℂ) • P_I + Q) * ((δ : ℂ) • P_I + Q) = 1 - ((1 - δ ^ 2 : ℝ) : ℂ) • P_I
    rw [ortho_proj_smul_mul P_I Q _ _ hPI2 hPI_Q hQ_PI hQ2, hQ_eq]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [← expVal_conjTranspose_mul_self (abnLambda ℓ j δ) v, hΛ_sq]
  have hsub : expVal ((1 : ABNMat n D) - ((1 - δ ^ 2 : ℝ) : ℂ) • (P_Iᴴ * P_I)) v =
      expVal (1 : ABNMat n D) v - (1 - δ ^ 2) * expVal (P_Iᴴ * P_I) v := by
    have hrew : (1 : ABNMat n D) - ((1 - δ ^ 2 : ℝ) : ℂ) • (P_Iᴴ * P_I) =
        1 + ((-(1 - δ ^ 2) : ℝ) : ℂ) • (P_Iᴴ * P_I) := by
      ext a b; simp; ring
    rw [hrew, expVal_add, expVal_real_smul]
    ring
  rw [hsub]
  have hone : expVal (1 : ABNMat n D) v = ∑ x : ABNSystem n D, ‖v x‖ ^ 2 := by
    have h1sq : (1 : ABNMat n D)ᴴ * 1 = 1 := by simp
    rw [← h1sq, expVal_conjTranspose_mul_self]
    simp
  rw [hone]
  have hcoeff : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have hproj_nn : 0 ≤ expVal (P_Iᴴ * P_I) v := expVal_conjTranspose_mul_self_nonneg P_I v
  nlinarith [mul_nonneg hcoeff hproj_nn]

/-- Any Hermitian idempotent `P` (`Pᴴ = P`, `P * P = P`) is a norm-`1` contraction. -/
theorem norm_sq_proj_mulVec_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hHerm : Pᴴ = P) (hIdem : P * P = P) (v : ι → ℂ) :
    (∑ x : ι, ‖(P *ᵥ v) x‖ ^ 2) ≤ ∑ x : ι, ‖v x‖ ^ 2 := by
  have hdiff_herm : (1 - P)ᴴ = 1 - P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hHerm]
  have hdiff_idem : (1 - P) * (1 - P) = 1 - P := one_sub_idem hIdem
  have hsum : Pᴴ * P + (1 - P)ᴴ * (1 - P) = 1 := by
    rw [hHerm, hIdem, hdiff_herm, hdiff_idem]; abel
  have hone : expVal (1 : Matrix ι ι ℂ) v = ∑ x : ι, ‖v x‖ ^ 2 := by
    have h1sq : (1 : Matrix ι ι ℂ)ᴴ * 1 = 1 := by simp
    rw [← h1sq, expVal_conjTranspose_mul_self]; simp
  have hexp := congrArg (fun M => expVal M v) hsum
  rw [expVal_add, expVal_conjTranspose_mul_self P v, hone] at hexp
  have hnn : 0 ≤ expVal ((1 - P)ᴴ * (1 - P)) v := expVal_conjTranspose_mul_self_nonneg (1 - P) v
  linarith

/-- When `0 ≤ δ ≤ 1`, `abnSingleInTerm hD j δ` is itself an `IsKernelNormOneRescaled` check. -/
theorem isKernelNormOneRescaled_self_abnSingleInTerm {n D : ℕ} (hD : 0 < D) (j : Fin n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsKernelNormOneRescaled (abnSingleInTerm hD j δ) (abnSingleInTerm hD j δ) := by
  let ℓ0 : Fin D := ⟨0, hD⟩
  let P1 : ABNMat n D := Matrix.diagonal fun x => if x.1 (ℓ0, j, 0) = 1 then 1 else 0
  have hsq : abnSingleInTerm hD j δ = (P1 * abnLambda ℓ0 j δ)ᴴ * (P1 * abnLambda ℓ0 j δ) :=
    abnInTerm_eq_sq ℓ0 j δ
  refine ⟨?_, ?_, fun _ => Iff.rfl⟩
  · rw [hsq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · intro Φ
    rw [hsq]
    refine ⟨expVal_conjTranspose_mul_self_nonneg _ Φ, ?_⟩
    rw [expVal_conjTranspose_mul_self, ← Matrix.mulVec_mulVec]
    have hP1_le : (∑ x : ABNSystem n D, ‖(P1 *ᵥ (abnLambda ℓ0 j δ *ᵥ Φ)) x‖ ^ 2) ≤
        ∑ x : ABNSystem n D, ‖(abnLambda ℓ0 j δ *ᵥ Φ) x‖ ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      dsimp [P1]
      rw [Matrix.mulVec_diagonal]
      split_ifs <;> simp
    exact hP1_le.trans (norm_sq_abnLambda_mulVec_le ℓ0 j hδ0 hδ1 Φ)

/-- When `0 ≤ δ ≤ 1` and `g.U ∈ unitaryGroup`, `abnGatePropTerm ℓ g δ` is itself an
`IsKernelNormOneRescaled` check. -/
theorem isKernelNormOneRescaled_self_abnGatePropTerm {n D : ℕ} (ℓ : Fin D)
    (g : ABNTwoQubitGate n) (hU : g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsKernelNormOneRescaled (abnGatePropTerm ℓ g δ) (abnGatePropTerm ℓ g δ) := by
  by_cases hlt : ℓ.1 + 1 < D
  · let ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
    let Λ₄ := abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ * abnLambda ℓ' g.j₁ δ * abnLambda ℓ' g.j₂ δ
    let M := (1 - abnBulkChoiProj ℓ hlt g) * Λ₄
    have hsq : abnGatePropTerm ℓ g δ = Mᴴ * M := abnGatePropTerm_of_lt_eq_sq ℓ hlt g hU δ
    refine ⟨?_, ?_, fun _ => Iff.rfl⟩
    · rw [hsq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · intro Φ
      rw [hsq]
      refine ⟨expVal_conjTranspose_mul_self_nonneg M Φ, ?_⟩
      rw [expVal_conjTranspose_mul_self]
      dsimp only [M, Λ₄]
      simp only [← Matrix.mulVec_mulVec]
      have hP_herm : (1 - abnBulkChoiProj ℓ hlt g)ᴴ = 1 - abnBulkChoiProj ℓ hlt g := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, conjTranspose_abnBulkChoiProj]
      have hP_idem : (1 - abnBulkChoiProj ℓ hlt g) * (1 - abnBulkChoiProj ℓ hlt g) =
          1 - abnBulkChoiProj ℓ hlt g :=
        one_sub_idem (abnBulkChoiProj_mul_self ℓ hlt g hU)
      refine (norm_sq_proj_mulVec_le hP_herm hP_idem _).trans ?_
      refine (norm_sq_abnLambda_mulVec_le ℓ g.j₁ hδ0 hδ1 _).trans ?_
      refine (norm_sq_abnLambda_mulVec_le ℓ g.j₂ hδ0 hδ1 _).trans ?_
      refine (norm_sq_abnLambda_mulVec_le ℓ' g.j₁ hδ0 hδ1 _).trans ?_
      exact norm_sq_abnLambda_mulVec_le ℓ' g.j₂ hδ0 hδ1 Φ
  · let Λ₂ := abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ
    let M := (1 - abnFinalChoiProj ℓ g) * Λ₂
    have hsq : abnGatePropTerm ℓ g δ = Mᴴ * M := abnGatePropTerm_of_not_lt_eq_sq ℓ hlt g hU δ
    refine ⟨?_, ?_, fun _ => Iff.rfl⟩
    · rw [hsq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · intro Φ
      rw [hsq]
      refine ⟨expVal_conjTranspose_mul_self_nonneg M Φ, ?_⟩
      rw [expVal_conjTranspose_mul_self]
      dsimp only [M, Λ₂]
      simp only [← Matrix.mulVec_mulVec]
      have hP_herm : (1 - abnFinalChoiProj ℓ g)ᴴ = 1 - abnFinalChoiProj ℓ g := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, conjTranspose_abnFinalChoiProj]
      have hP_idem : (1 - abnFinalChoiProj ℓ g) * (1 - abnFinalChoiProj ℓ g) =
          1 - abnFinalChoiProj ℓ g :=
        one_sub_idem (abnFinalChoiProj_mul_self ℓ g hU)
      refine (norm_sq_proj_mulVec_le hP_herm hP_idem _).trans ?_
      refine (norm_sq_abnLambda_mulVec_le ℓ g.j₁ hδ0 hδ1 _).trans ?_
      exact norm_sq_abnLambda_mulVec_le ℓ g.j₂ hδ0 hδ1 Φ

/-- Hermiticity of `abnHParent` when every circuit layer is wire-partitioning. -/
theorem conjTranspose_abnHParent {n D : ℕ} (hD : 0 < D) (a : ℕ)
    (layers : Fin D → List (ABNTwoQubitGate n))
    (hpart : ∀ ℓ : Fin D, IsWirePartitionLayer (layers ℓ)) (δ : ℝ) :
    (abnHParent hD a layers δ)ᴴ = abnHParent hD a layers δ := by
  have hlist_herm : ∀ (L : List (ABNMat n D)),
      (∀ M ∈ L, Mᴴ = M) → L.sumᴴ = L.sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons M Ms ih =>
        intro hL
        rw [List.sum_cons, Matrix.conjTranspose_add, hL M List.mem_cons_self,
          ih (fun N hN => hL N (List.mem_cons_of_mem M hN))]
  unfold abnHParent abnHIn
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [abnInTerm_eq_sq ⟨0, hD⟩ j δ, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    · exact Matrix.conjTranspose_zero
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    refine hlist_herm _ ?_
    intro M hM
    rcases List.mem_map.mp hM with ⟨g, hg, rfl⟩
    have hU := (hpart ℓ).1 g hg
    by_cases hlt : ℓ.1 + 1 < D
    · rw [abnGatePropTerm_of_lt_eq_sq ℓ hlt g hU δ, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    · rw [abnGatePropTerm_of_not_lt_eq_sq ℓ hlt g hU δ, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]

/-- Prefix Bell-Pauli evolution `W_{s-1} P_{s-1} ... W_0 P_0 ξ` for an arbitrary layer-operator
schedule `W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ`. -/
def abnCustomPrefix {n D : ℕ} (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (P : Fin D × Fin n → ABNBellLabel) :
    ∀ (s : ℕ), s ≤ D → (ABNOut n → ℂ) → (ABNOut n → ℂ)
  | 0, _, ξ => ξ
  | s + 1, hs, ξ =>
      let prev := abnCustomPrefix W P s (Nat.le_of_succ_le hs) ξ
      let Ps := bellPauliStringOp (fun j => P (⟨s, hs⟩, j))
      W ⟨s, hs⟩ *ᵥ (Ps *ᵥ prev)

/-- Shifted-EPR tensor-network vector `∑_P blockBellWeight δ P · |Φ_P⟩ ⊗ (U_P(W) ξ)` for a custom
layer-operator schedule `W`. -/
def abnCustomPEPSVec {n D : ℕ} (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (δ : ℝ) (ξ : ABNOut n → ℂ) : ABNVec n D :=
  abnBellFamilyVec δ (fun P => abnCustomPrefix W P D (le_refl D) ξ)

/-- Canonical `ABN24` shifted-EPR PEPS state `abnPEPSVec layers δ ξ`. -/
def abnPEPSVec {n D : ℕ} (layers : Fin D → List (ABNTwoQubitGate n))
    (δ : ℝ) (ξ : ABNOut n → ℂ) : ABNVec n D :=
  abnCustomPEPSVec (fun ℓ => abnLayerUnitary (layers ℓ)) δ ξ

theorem isUnitVec_abnCustomPrefix {n D : ℕ}
    {W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ}
    (hW : ∀ ℓ : Fin D, W ℓ ∈ Matrix.unitaryGroup (ABNOut n) ℂ)
    (P : Fin D × Fin n → ABNBellLabel) :
    ∀ (s : ℕ) (hs : s ≤ D) {ξ : ABNOut n → ℂ},
      IsUnitVec ξ → IsUnitVec (abnCustomPrefix W P s hs ξ)
  | 0, _, _, hξ => hξ
  | s + 1, hs, _, hξ => by
      unfold abnCustomPrefix
      apply isUnitVec_mulVec_unitary (hW ⟨s, hs⟩)
      apply isUnitVec_mulVec_unitary (bellPauliStringOp_mem_unitaryGroup _)
      exact isUnitVec_abnCustomPrefix hW P s (Nat.le_of_succ_le hs) hξ

theorem dotProduct_abnCustomPrefix {n D : ℕ}
    {W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ}
    (hW : ∀ ℓ : Fin D, W ℓ ∈ Matrix.unitaryGroup (ABNOut n) ℂ)
    (P : Fin D × Fin n → ABNBellLabel) :
    ∀ (s : ℕ) (hs : s ≤ D) (ξ₁ ξ₂ : ABNOut n → ℂ),
      star (abnCustomPrefix W P s hs ξ₁) ⬝ᵥ abnCustomPrefix W P s hs ξ₂ = star ξ₁ ⬝ᵥ ξ₂
  | 0, _, _, _ => rfl
  | s + 1, hs, ξ₁, ξ₂ => by
      have hdot_u : ∀ {M : Matrix (ABNOut n) (ABNOut n) ℂ},
          M ∈ Matrix.unitaryGroup (ABNOut n) ℂ →
          ∀ u v : ABNOut n → ℂ, star (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = star u ⬝ᵥ v := by
        intro M hM u v
        have hu : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu,
          Matrix.vecMul_one]
      unfold abnCustomPrefix
      rw [hdot_u (hW ⟨s, hs⟩), hdot_u (bellPauliStringOp_mem_unitaryGroup _)]
      exact dotProduct_abnCustomPrefix hW P s (Nat.le_of_succ_le hs) ξ₁ ξ₂

theorem abnLayerUnitary_mem_unitaryGroup {n : ℕ} {L : List (ABNTwoQubitGate n)}
    (hL : IsWirePartitionLayer L) :
    abnLayerUnitary L ∈ Matrix.unitaryGroup (ABNOut n) ℂ := by
  unfold abnLayerUnitary
  refine list_prod_mem_unitaryGroup _ fun M hM => ?_
  rcases List.mem_map.mp hM with ⟨g, hg, rfl⟩
  exact abnGateUnitary_mem_unitaryGroup g (hL.1 g hg)

theorem dotProduct_abnPEPSVec {n D : ℕ}
    {layers : Fin D → List (ABNTwoQubitGate n)}
    (hpart : ∀ ℓ : Fin D, IsWirePartitionLayer (layers ℓ))
    (δ : ℝ) (ξ₁ ξ₂ : ABNOut n → ℂ) :
    star (abnPEPSVec layers δ ξ₁) ⬝ᵥ abnPEPSVec layers δ ξ₂ = star ξ₁ ⬝ᵥ ξ₂ := by
  unfold abnPEPSVec abnCustomPEPSVec
  rw [dotProduct_abnBellFamilyVec]
  have hW : ∀ ℓ : Fin D, abnLayerUnitary (layers ℓ) ∈ Matrix.unitaryGroup (ABNOut n) ℂ :=
    fun ℓ => abnLayerUnitary_mem_unitaryGroup (hpart ℓ)
  simp_rw [dotProduct_abnCustomPrefix hW, ← Finset.sum_mul]
  have hsum : (∑ P : Fin D × Fin n → ABNBellLabel, (((blockBellWeight δ P) ^ 2 : ℝ) : ℂ)) = 1 := by
    exact_mod_cast sum_blockBellWeight_sq n D δ
  rw [hsum, one_mul]

theorem isUnitVec_abnPEPSVec {n D : ℕ}
    {layers : Fin D → List (ABNTwoQubitGate n)}
    (hpart : ∀ ℓ : Fin D, IsWirePartitionLayer (layers ℓ))
    (δ : ℝ) {ξ : ABNOut n → ℂ} (hξ : IsUnitVec ξ) :
    IsUnitVec (abnPEPSVec layers δ ξ) := by
  unfold abnPEPSVec abnCustomPEPSVec
  refine isUnitVec_abnBellFamilyVec δ fun P => ?_
  exact isUnitVec_abnCustomPrefix (fun ℓ => abnLayerUnitary_mem_unitaryGroup (hpart ℓ)) P
    D (le_refl D) hξ

/-- Product of `abnLambda loc.1 loc.2 δ` over a list of shifted-EPR locations. -/
def abnLambdaList {n D : ℕ} (δ : ℝ) (L : List (Fin D × Fin n)) : ABNMat n D :=
  (L.map fun loc => abnLambda loc.1 loc.2 δ).prod

/-- Global uniformizing product `∏_{loc ∈ Finset.univ} abnLambda loc.1 loc.2 δ`. -/
def abnLambdaUniv {n D : ℕ} (δ : ℝ) : ABNMat n D :=
  abnLambdaList δ (Finset.univ : Finset (Fin D × Fin n)).toList

theorem abnLambdaList_mulVec_eq_zero_iff {n D : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    ∀ (L : List (Fin D × Fin n)) (v : ABNVec n D),
      abnLambdaList δ L *ᵥ v = 0 ↔ v = 0
  | [], v => by simp [abnLambdaList]
  | loc :: Ls, v => by
      simp only [abnLambdaList, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      rw [abnLambda_mulVec_eq_zero_iff loc.1 loc.2 hδ]
      exact abnLambdaList_mulVec_eq_zero_iff hδ Ls v

theorem abnLambdaList_mulVec_bulkTerm {n D : ℕ} (δ : ℝ)
    (Q : Fin D × Fin n → ABNBellLabel) (f : ABNOut n → ℂ) :
    ∀ (L : List (Fin D × Fin n)),
      abnLambdaList δ L *ᵥ (fun z : ABNSystem n D => blockBulkBellVec Q z.1 * f z.2) =
        ((L.map fun loc => (if Q loc = .bI then δ else 1 : ℝ)).prod : ℂ) •
          (fun z : ABNSystem n D => blockBulkBellVec Q z.1 * f z.2)
  | [] => by
      funext z
      simp [abnLambdaList]
  | loc :: Ls => by
      simp only [abnLambdaList, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      change abnLambda loc.1 loc.2 δ *ᵥ
          (abnLambdaList δ Ls *ᵥ (fun z : ABNSystem n D => blockBulkBellVec Q z.1 * f z.2)) = _
      rw [abnLambdaList_mulVec_bulkTerm δ Q f Ls, Matrix.mulVec_smul]
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, abnLambda_mulVec_bulkTerm]
      push_cast
      ring

theorem abnLambdaUniv_mulVec_bulkTerm {n D : ℕ} (δ : ℝ)
    (Q : Fin D × Fin n → ABNBellLabel) (f : ABNOut n → ℂ) :
    abnLambdaUniv δ *ᵥ (fun z : ABNSystem n D => blockBulkBellVec Q z.1 * f z.2) =
      ((∏ loc : Fin D × Fin n, (if Q loc = .bI then δ else 1 : ℝ)) : ℂ) •
        (fun z : ABNSystem n D => blockBulkBellVec Q z.1 * f z.2) := by
  unfold abnLambdaUniv
  rw [abnLambdaList_mulVec_bulkTerm]
  have hprod : ((Finset.univ : Finset (Fin D × Fin n)).toList.map
      (fun loc => (if Q loc = .bI then δ else 1 : ℝ))).prod =
      ∏ loc : Fin D × Fin n, (if Q loc = .bI then δ else 1 : ℝ) := by
    simp [← Finset.prod_map_toList]
  rw [hprod]
  push_cast
  rfl

theorem blockBellWeight_mul_univ_lambda {n D : ℕ} (δ : ℝ)
    (P : Fin D × Fin n → ABNBellLabel) :
    blockBellWeight δ P * (∏ loc : Fin D × Fin n, (if P loc = .bI then δ else 1 : ℝ)) =
      ((Real.sqrt (1 + 3 * δ ^ 2))⁻¹) ^ (D * n) * δ ^ (D * n) := by
  unfold blockBellWeight
  rw [mul_assoc]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_add]
  congr 1
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin D × Fin n))) (p := fun loc => P loc = .bI)
  have huniv : (Finset.univ : Finset (Fin D × Fin n)).card = D * n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hnot : (Finset.univ.filter fun x => P x ≠ .bI) =
      (Finset.univ.filter fun x => ¬ (P x = .bI)) := rfl
  rw [hnot]
  omega

/-- Undeformed (`δ = 1`) rank-1 step history amplitude up to layer `k` (`k + 1 ≤ D`). -/
def abnRawStepHistory {n D : ℕ} (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (ξ : ABNOut n → ℂ) :
    ∀ (k : ℕ), k + 1 ≤ D → ABNBulk n D → ABNOut n → ℂ
  | 0, hk, b, z =>
      W ⟨0, hk⟩ z (fun j => b (⟨0, hk⟩, j, 1)) * ξ (fun j => b (⟨0, hk⟩, j, 0))
  | k + 1, hk, b, z =>
      W ⟨k + 1, hk⟩ z (fun j => b (⟨k + 1, hk⟩, j, 1)) *
        abnRawStepHistory W ξ k (Nat.le_of_succ_le hk) b (fun j => b (⟨k + 1, hk⟩, j, 0))

/-- Undeformed (`δ = 1`) full `D`-layer history state `(b, y) ↦ W_{D-1}(y, b_{D-1, 1}) ··· ξ(b_{0, 0})`. -/
def abnRawHistoryVec {n D : ℕ} (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (hD : 0 < D) (ξ : ABNOut n → ℂ) : ABNVec n D :=
  fun x => abnRawStepHistory W ξ (D - 1) (Nat.sub_add_cancel hD).le x.1 x.2

/-- Exact single-layer Bell contraction:
`∑_{Q : Fin n → ABNBellLabel} (∏_j (Q j).vec (b0_j, b1_j)) · (M *ᵥ (bellPauliStringOp Q *ᵥ v)) z = (√2)^n · M z b1 · v b0`. -/
private theorem sum_layer_bell_pauli_contract {n : ℕ}
    (M : Matrix (ABNOut n) (ABNOut n) ℂ) (v : ABNOut n → ℂ)
    (b0 b1 z : ABNOut n) :
    (∑ Q : Fin n → ABNBellLabel,
      (∏ j : Fin n, (Q j).vec (b0 j, b1 j)) *
        (M *ᵥ (bellPauliStringOp Q *ᵥ v)) z) =
    (((Real.sqrt 2 : ℝ) : ℂ) ^ n) * M z b1 * v b0 := by
  have hexp : ∀ Q : Fin n → ABNBellLabel,
      (∏ j : Fin n, (Q j).vec (b0 j, b1 j)) * (M *ᵥ (bellPauliStringOp Q *ᵥ v)) z =
      ∑ u : ABNOut n, ∑ w : ABNOut n,
        M z u * v w * ∏ j : Fin n, ((Q j).vec (b0 j, b1 j) * (Q j).pauliMat (u j) (w j)) := by
    intro Q
    simp only [Matrix.mulVec, dotProduct, bellPauliStringOp, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
  have hinner : ∀ (u w : ABNOut n),
      (∑ Q : Fin n → ABNBellLabel,
        M z u * v w * ∏ j : Fin n, ((Q j).vec (b0 j, b1 j) * (Q j).pauliMat (u j) (w j))) =
      if b0 = w ∧ b1 = u then (((Real.sqrt 2 : ℝ) : ℂ) ^ n) * M z u * v w else 0 := by
    intro u w
    rw [← Finset.mul_sum,
      (Fintype.prod_sum (fun (j : Fin n) (p : ABNBellLabel) =>
        p.vec (b0 j, b1 j) * p.pauliMat (u j) (w j))).symm]
    simp_rw [ABNBellLabel.sum_vec_mul_pauliMat]
    by_cases h : b0 = w ∧ b1 = u
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · rw [if_neg h]
      have hex : ∃ j₀ : Fin n, ¬ (b0 j₀ = w j₀ ∧ b1 j₀ = u j₀) := by
        by_contra hall; push Not at hall
        exact h ⟨funext fun j => (hall j).1, funext fun j => (hall j).2⟩
      rcases hex with ⟨j₀, hj₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀), mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_eq_single b1]
  · rw [Finset.sum_eq_single b0]
    · simp
    · intro w _ hw
      have hn : ¬ (b0 = w ∧ b1 = b1) := fun hc => hw hc.1.symm
      exact if_neg hn
    · intro h; exact absurd (Finset.mem_univ b0) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun w _ => ?_
    have hn : ¬ (b0 = w ∧ b1 = u) := fun hc => hu hc.2.symm
    exact if_neg hn
  · intro h; exact absurd (Finset.mem_univ b1) h

private theorem abnCustomPrefix_congr {n D : ℕ}
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    {P₁ P₂ : Fin D × Fin n → ABNBellLabel}
    (ξ : ABNOut n → ℂ) :
    ∀ (s : ℕ) (hs : s ≤ D),
      (∀ (ℓ : Fin D) (j : Fin n), ℓ.1 < s → P₁ (ℓ, j) = P₂ (ℓ, j)) →
      abnCustomPrefix W P₁ s hs ξ = abnCustomPrefix W P₂ s hs ξ
  | 0, _, _ => rfl
  | s + 1, hs, hEq => by
      unfold abnCustomPrefix
      have hprev := abnCustomPrefix_congr W ξ s (Nat.le_of_succ_le hs)
        (fun ℓ j hlt => hEq ℓ j (Nat.lt_succ_of_lt hlt))
      have hlast : (fun j => P₁ (⟨s, hs⟩, j)) = (fun j => P₂ (⟨s, hs⟩, j)) :=
        funext fun j => hEq ⟨s, hs⟩ j (Nat.lt_succ_self s)
      rw [hprev, hlast]

/-- Exact Bell-contraction identity up to step `k + 1 ≤ D`. -/
private theorem sum_bell_abnCustomPrefix_eq_rawStepHistory {n D : ℕ}
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (ξ : ABNOut n → ℂ) (b : ABNBulk n D) :
    ∀ (k : ℕ) (hk : k + 1 ≤ D) (z : ABNOut n),
      (∑ P : Fin (k + 1) × Fin n → ABNBellLabel,
        (∏ loc : Fin (k + 1) × Fin n,
          (P loc).vec (b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 hk⟩, loc.2, 0),
                       b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 hk⟩, loc.2, 1))) *
        abnCustomPrefix W
          (fun loc => if h : loc.1.1 < k + 1 then P (⟨loc.1.1, h⟩, loc.2) else .bI)
          (k + 1) hk ξ z) =
      (((Real.sqrt 2 : ℝ) : ℂ) ^ ((k + 1) * n)) * abnRawStepHistory W ξ k hk b z
  | 0, hk, z => by
      let e0 : (Fin 1 × Fin n → ABNBellLabel) ≃ (Fin n → ABNBellLabel) :=
        { toFun := fun P j => P (0, j)
          invFun := fun Q loc => Q loc.2
          left_inv := fun P => by
            funext ⟨i, j⟩
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi; rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e0.symm]
      have hpt : ∀ Q : Fin n → ABNBellLabel,
          (∏ loc : Fin 1 × Fin n,
            (e0.symm Q loc).vec (b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 hk⟩, loc.2, 0),
                                 b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 hk⟩, loc.2, 1))) *
          abnCustomPrefix W
            (fun loc => if h : loc.1.1 < 1 then e0.symm Q (⟨loc.1.1, h⟩, loc.2) else .bI)
            1 hk ξ z =
          (∏ j : Fin n, (Q j).vec (b (⟨0, hk⟩, j, 0), b (⟨0, hk⟩, j, 1))) *
            (W ⟨0, hk⟩ *ᵥ (bellPauliStringOp Q *ᵥ ξ)) z := by
        intro Q
        refine congrArg₂ (· * ·) ?_ ?_
        · rw [Fintype.prod_prod_type, Fin.prod_univ_one]
          rfl
        · unfold abnCustomPrefix
          have hQ : (fun j =>
              if h : (⟨0, hk⟩ : Fin D).1 < 1 then e0.symm Q (⟨0, h⟩, j) else .bI) = Q := by
            funext j; simp [e0]
          rw [hQ]; rfl
      simp_rw [hpt]
      rw [zero_add, Nat.one_mul, sum_layer_bell_pauli_contract]
      unfold abnRawStepHistory
      ring
  | k + 1, hk, z => by
      let eStep : (Fin (k + 2) × Fin n → ABNBellLabel) ≃
          (Fin (k + 1) × Fin n → ABNBellLabel) × (Fin n → ABNBellLabel) :=
        { toFun := fun P => (fun loc => P (loc.1.castSucc, loc.2), fun j => P (Fin.last (k + 1), j))
          invFun := fun pq loc =>
            if h : loc.1.1 < k + 1 then pq.1 (⟨loc.1.1, h⟩, loc.2) else pq.2 loc.2
          left_inv := fun P => by
            funext ⟨i, j⟩
            by_cases h : i.1 < k + 1
            · simp only [h, ↓reduceDIte]
              exact congrArg P (Prod.ext (Fin.ext rfl) rfl)
            · simp only [h, ↓reduceDIte]
              have hi2 := i.2
              have hil : i = Fin.last (k + 1) := Fin.ext (by dsimp [Fin.last]; omega)
              subst hil; rfl
          right_inv := fun ⟨P₀, Q⟩ => by
            apply Prod.ext
            · funext ⟨i, j⟩
              dsimp only
              have hi : (i.castSucc).1 < k + 1 := i.2
              rw [dif_pos hi]; rfl
            · funext j
              dsimp only
              have hn : ¬ ((Fin.last (k + 1)).1 < k + 1) := Nat.lt_irrefl (k + 1)
              rw [dif_neg hn] }
      rw [← Equiv.sum_comp eStep.symm, Fintype.sum_prod_type]
      have hterm : ∀ (P₀ : Fin (k + 1) × Fin n → ABNBellLabel) (Q : Fin n → ABNBellLabel),
          (∏ loc : Fin (k + 2) × Fin n,
            (eStep.symm (P₀, Q) loc).vec
              (b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 hk⟩, loc.2, 0),
               b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 hk⟩, loc.2, 1))) *
          abnCustomPrefix W
            (fun loc => if h : loc.1.1 < k + 2 then eStep.symm (P₀, Q) (⟨loc.1.1, h⟩, loc.2) else .bI)
            (k + 2) hk ξ z =
          (∏ loc : Fin (k + 1) × Fin n,
            (P₀ loc).vec (b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 (Nat.le_of_succ_le hk)⟩, loc.2, 0),
                          b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 (Nat.le_of_succ_le hk)⟩, loc.2, 1))) *
          ((∏ j : Fin n, (Q j).vec (b (⟨k + 1, hk⟩, j, 0), b (⟨k + 1, hk⟩, j, 1))) *
            (W ⟨k + 1, hk⟩ *ᵥ (bellPauliStringOp Q *ᵥ
              abnCustomPrefix W
                (fun loc => if h : loc.1.1 < k + 1 then P₀ (⟨loc.1.1, h⟩, loc.2) else .bI)
                (k + 1) (Nat.le_of_succ_le hk) ξ)) z) := by
        intro P₀ Q
        have hprod_split :
            (∏ loc : Fin (k + 2) × Fin n,
              (eStep.symm (P₀, Q) loc).vec
                (b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 hk⟩, loc.2, 0),
                 b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 hk⟩, loc.2, 1))) =
            (∏ loc : Fin (k + 1) × Fin n,
              (P₀ loc).vec (b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 (Nat.le_of_succ_le hk)⟩, loc.2, 0),
                            b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 (Nat.le_of_succ_le hk)⟩, loc.2, 1))) *
            (∏ j : Fin n, (Q j).vec (b (⟨k + 1, hk⟩, j, 0), b (⟨k + 1, hk⟩, j, 1))) := by
          rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc, Fintype.prod_prod_type]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            have hi : (i.castSucc).1 < k + 1 := i.2
            dsimp only [eStep, Equiv.coe_fn_symm_mk]
            rw [dif_pos hi]; rfl
          · refine Finset.prod_congr rfl fun j _ => ?_
            have hn : ¬ ((Fin.last (k + 1)).1 < k + 1) := Nat.lt_irrefl (k + 1)
            dsimp only [eStep, Equiv.coe_fn_symm_mk]
            rw [dif_neg hn]; rfl
        rw [hprod_split, mul_assoc]
        congr 1; congr 1
        conv_lhs => rw [abnCustomPrefix]
        have hQ : (fun j =>
            if h : (⟨k + 1, hk⟩ : Fin D).1 < k + 2 then
              eStep.symm (P₀, Q) (⟨(⟨k + 1, hk⟩ : Fin D).1, h⟩, j) else .bI) = Q := by
          funext j
          have h1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
          have hn : ¬ (k + 1 < k + 1) := Nat.lt_irrefl (k + 1)
          dsimp only [eStep, Equiv.coe_fn_symm_mk]
          rw [dif_pos h1, dif_neg hn]
        have hpre : abnCustomPrefix W
            (fun loc => if h : loc.1.1 < k + 2 then eStep.symm (P₀, Q) (⟨loc.1.1, h⟩, loc.2) else .bI)
            (k + 1) (Nat.le_of_succ_le hk) ξ =
            abnCustomPrefix W
              (fun loc => if h : loc.1.1 < k + 1 then P₀ (⟨loc.1.1, h⟩, loc.2) else .bI)
              (k + 1) (Nat.le_of_succ_le hk) ξ := by
          refine abnCustomPrefix_congr W ξ (k + 1) (Nat.le_of_succ_le hk) fun ℓ j hlt => ?_
          have hlt2 : ℓ.1 < k + 2 := Nat.lt_succ_of_lt hlt
          dsimp only [eStep, Equiv.coe_fn_symm_mk]
          rw [dif_pos hlt2, dif_pos hlt, dif_pos hlt]
        rw [hQ, hpre]
      simp_rw [hterm, ← Finset.mul_sum, sum_layer_bell_pauli_contract]
      have hfactor : ∀ P₀ : Fin (k + 1) × Fin n → ABNBellLabel,
          (∏ loc : Fin (k + 1) × Fin n,
            (P₀ loc).vec (b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 (Nat.le_of_succ_le hk)⟩, loc.2, 0),
                          b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 (Nat.le_of_succ_le hk)⟩, loc.2, 1))) *
          ((((Real.sqrt 2 : ℝ) : ℂ) ^ n) *
            W ⟨k + 1, hk⟩ z (fun j => b (⟨k + 1, hk⟩, j, 1)) *
            abnCustomPrefix W
              (fun loc => if h : loc.1.1 < k + 1 then P₀ (⟨loc.1.1, h⟩, loc.2) else .bI)
              (k + 1) (Nat.le_of_succ_le hk) ξ (fun j => b (⟨k + 1, hk⟩, j, 0))) =
          ((((Real.sqrt 2 : ℝ) : ℂ) ^ n) * W ⟨k + 1, hk⟩ z (fun j => b (⟨k + 1, hk⟩, j, 1))) *
          ((∏ loc : Fin (k + 1) × Fin n,
            (P₀ loc).vec (b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 (Nat.le_of_succ_le hk)⟩, loc.2, 0),
                          b (⟨loc.1.1, Nat.lt_of_lt_of_le loc.1.2 (Nat.le_of_succ_le hk)⟩, loc.2, 1))) *
            abnCustomPrefix W
              (fun loc => if h : loc.1.1 < k + 1 then P₀ (⟨loc.1.1, h⟩, loc.2) else .bI)
              (k + 1) (Nat.le_of_succ_le hk) ξ (fun j => b (⟨k + 1, hk⟩, j, 0))) :=
        fun _ => by ring
      simp_rw [hfactor, ← Finset.mul_sum,
        sum_bell_abnCustomPrefix_eq_rawStepHistory W ξ b k (Nat.le_of_succ_le hk)
          (fun j => b (⟨k + 1, hk⟩, j, 0))]
      rw [Nat.add_mul, one_mul, pow_add]
      conv_rhs => rw [abnRawStepHistory]
      ring

/-- **Master Uniformization Identity:**
`abnLambdaUniv δ *ᵥ abnCustomPEPSVec W δ ξ = c_univ • abnRawHistoryVec W hD ξ`. -/
theorem abnLambdaUniv_mulVec_abnCustomPEPSVec {n D : ℕ} (hD : 0 < D)
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ) (δ : ℝ) (ξ : ABNOut n → ℂ) :
    abnLambdaUniv δ *ᵥ abnCustomPEPSVec W δ ξ =
      ((((((Real.sqrt (1 + 3 * δ ^ 2))⁻¹) ^ (D * n) * δ ^ (D * n) : ℝ) : ℂ) *
        (((Real.sqrt 2 : ℝ) : ℂ) ^ (D * n)))) • abnRawHistoryVec W hD ξ := by
  have hfun : abnCustomPEPSVec W δ ξ =
      ∑ P : Fin D × Fin n → ABNBellLabel,
        ((blockBellWeight δ P : ℝ) : ℂ) •
          (fun z : ABNSystem n D => blockBulkBellVec P z.1 * abnCustomPrefix W P D (le_refl D) ξ z.2) := by
    funext z
    simp only [abnCustomPEPSVec, abnBellFamilyVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
  rw [hfun]
  have hlin : ∀ (S : Finset (Fin D × Fin n → ABNBellLabel))
      (g : (Fin D × Fin n → ABNBellLabel) → ABNVec n D),
      abnLambdaUniv δ *ᵥ ∑ P ∈ S, g P = ∑ P ∈ S, abnLambdaUniv δ *ᵥ g P := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | @insert P s hP ih => rw [Finset.sum_insert hP, Matrix.mulVec_add, ih, Finset.sum_insert hP]
  rw [hlin]
  funext ⟨b, y⟩
  rw [Finset.sum_apply]
  have hpt : ∀ P : Fin D × Fin n → ABNBellLabel,
      (abnLambdaUniv δ *ᵥ
        (((blockBellWeight δ P : ℝ) : ℂ) •
          fun z : ABNSystem n D => blockBulkBellVec P z.1 * abnCustomPrefix W P D (le_refl D) ξ z.2))
        (b, y) =
      ((((Real.sqrt (1 + 3 * δ ^ 2))⁻¹) ^ (D * n) * δ ^ (D * n) : ℝ) : ℂ) *
        (blockBulkBellVec P b * abnCustomPrefix W P D (le_refl D) ξ y) := by
    intro P
    rw [Matrix.mulVec_smul, abnLambdaUniv_mulVec_bulkTerm, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hwt : (((blockBellWeight δ P : ℝ) : ℂ) *
        ((∏ loc : Fin D × Fin n, (if P loc = .bI then δ else 1 : ℝ)) : ℂ)) =
        ((((Real.sqrt (1 + 3 * δ ^ 2))⁻¹) ^ (D * n) * δ ^ (D * n) : ℝ) : ℂ) := by
      exact_mod_cast blockBellWeight_mul_univ_lambda δ P
    rw [hwt]
  simp_rw [hpt, ← Finset.mul_sum]
  rcases D with _ | D'
  · cases hD
  have hraw := sum_bell_abnCustomPrefix_eq_rawStepHistory W ξ b D' (le_refl (D' + 1)) y
  have hsum_eq :
      (∑ P : Fin (D' + 1) × Fin n → ABNBellLabel,
        blockBulkBellVec P b * abnCustomPrefix W P (D' + 1) (le_refl (D' + 1)) ξ y) =
      (((Real.sqrt 2 : ℝ) : ℂ) ^ ((D' + 1) * n)) * abnRawHistoryVec W hD ξ (b, y) := by
    change _ = (((Real.sqrt 2 : ℝ) : ℂ) ^ ((D' + 1) * n)) *
      abnRawStepHistory W ξ D' (le_refl (D' + 1)) b y
    rw [← hraw]
    refine Finset.sum_congr rfl fun P _ => ?_
    congr 1
    have hcast : abnCustomPrefix W P (D' + 1) (le_refl (D' + 1)) ξ =
        abnCustomPrefix W
          (fun loc => if h : loc.1.1 < D' + 1 then P (⟨loc.1.1, h⟩, loc.2) else .bI)
          (D' + 1) (le_refl (D' + 1)) ξ := by
      refine abnCustomPrefix_congr W ξ (D' + 1) (le_refl (D' + 1)) fun ℓ j hlt => ?_
      simp [hlt]
    rw [hcast]
  rw [hsum_eq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-! ### Commutativity of `abnLambda` with Disjoint Local Projectors & `abnRawHistoryVec` Zero Energy -/

private theorem abnBellProj_mul_comm_inProj {n D : ℕ} (ℓ0 : Fin D) (j0 : Fin n)
    {ℓ : Fin D} {j : Fin n} (hne : (ℓ, j) ≠ (ℓ0, j0)) (p : ABNBellLabel) :
    let P1 : ABNMat n D := Matrix.diagonal fun x => if x.1 (ℓ0, j0, 0) = 1 then 1 else 0
    abnBellProj ℓ j p * P1 = P1 * abnBellProj ℓ j p := by
  intro P1
  ext x y
  dsimp [P1]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold abnBellProj
  simp only [Matrix.of_apply]
  by_cases hxy : x.2 = y.2 ∧
      ∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2), (ℓ', j') ≠ (ℓ, j) → x.1 (ℓ', j', h) = y.1 (ℓ', j', h)
  · rw [if_pos hxy]
    have h0 : x.1 (ℓ0, j0, 0) = y.1 (ℓ0, j0, 0) := hxy.2 ℓ0 j0 0 hne.symm
    rw [h0, mul_comm]
  · rw [if_neg hxy, zero_mul, mul_zero]

private theorem abnLambda_mul_comm_inProj {n D : ℕ} (ℓ0 : Fin D) (j0 : Fin n)
    {ℓ : Fin D} {j : Fin n} (hne : (ℓ, j) ≠ (ℓ0, j0)) (δ : ℝ) :
    let P1 : ABNMat n D := Matrix.diagonal fun x => if x.1 (ℓ0, j0, 0) = 1 then 1 else 0
    abnLambda ℓ j δ * P1 = P1 * abnLambda ℓ j δ := by
  intro P1
  unfold abnLambda
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [abnBellProj_mul_comm_inProj ℓ0 j0 hne .bI,
      abnBellProj_mul_comm_inProj ℓ0 j0 hne .bX,
      abnBellProj_mul_comm_inProj ℓ0 j0 hne .bXZ,
      abnBellProj_mul_comm_inProj ℓ0 j0 hne .bZ]

private theorem abnBellProj_mul_comm_bulkChoi {n D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D)
    (g : ABNTwoQubitGate n) {l : Fin D} {w : Fin n}
    (h1 : (l, w) ≠ (ℓ, g.j₁)) (h2 : (l, w) ≠ (ℓ, g.j₂))
    (h3 : (l, w) ≠ (⟨ℓ.1 + 1, hlt⟩, g.j₁)) (h4 : (l, w) ≠ (⟨ℓ.1 + 1, hlt⟩, g.j₂))
    (p : ABNBellLabel) :
    abnBellProj l w p * abnBulkChoiProj ℓ hlt g = abnBulkChoiProj ℓ hlt g * abnBellProj l w p := by
  set ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
  ext x y
  simp only [Matrix.mul_apply, abnBellProj, abnBulkChoiProj, Matrix.of_apply]
  let mkL : Fin 2 × Fin 2 → ABNSystem n D := fun ab =>
    (fun t => if (t.1, t.2.1) = (l, w) then (if t.2.2 = 0 then ab.1 else ab.2) else x.1 t, x.2)
  let mkR : Fin 2 × Fin 2 → ABNSystem n D := fun ab =>
    (fun t => if (t.1, t.2.1) = (l, w) then (if t.2.2 = 0 then ab.1 else ab.2) else y.1 t, y.2)
  by_cases hmatch : x.2 = y.2 ∧
      ∀ (l' : Fin D) (w' : Fin n) (h : Fin 2),
        (l', w') ≠ (l, w) →
        (l', w', h) ≠ (ℓ, g.j₁, 1) → (l', w', h) ≠ (ℓ, g.j₂, 1) →
        (l', w', h) ≠ (ℓ', g.j₁, 0) → (l', w', h) ≠ (ℓ', g.j₂, 0) →
        x.1 (l', w', h) = y.1 (l', w', h)
  · have hlhs :
        (∑ z : ABNSystem n D,
          (if x.2 = z.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
              (ℓ₁, j₁) ≠ (l, w) → x.1 (ℓ₁, j₁, h) = z.1 (ℓ₁, j₁, h) then
            p.vec (x.1 (l, w, 0), x.1 (l, w, 1)) * star (p.vec (z.1 (l, w, 0), z.1 (l, w, 1)))
          else 0) *
          (if z.2 = y.2 ∧ ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
              (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
              (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) → (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) →
              z.1 (l₁, w₁, h) = y.1 (l₁, w₁, h) then
            (4⁻¹ : ℂ) *
              g.U (z.1 (ℓ', g.j₁, 0), z.1 (ℓ', g.j₂, 0)) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1)) *
              star (g.U (y.1 (ℓ', g.j₁, 0), y.1 (ℓ', g.j₂, 0)) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))
          else 0)) =
        (p.vec (x.1 (l, w, 0), x.1 (l, w, 1)) * star (p.vec (y.1 (l, w, 0), y.1 (l, w, 1)))) *
          ((4⁻¹ : ℂ) *
            g.U (x.1 (ℓ', g.j₁, 0), x.1 (ℓ', g.j₂, 0)) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
            star (g.U (y.1 (ℓ', g.j₁, 0), y.1 (ℓ', g.j₂, 0)) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))) := by
      let z₀ := mkL (y.1 (l, w, 0), y.1 (l, w, 1))
      rw [Finset.sum_eq_single z₀]
      · have hz1 : x.2 = z₀.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → x.1 (ℓ₁, j₁, h) = z₀.1 (ℓ₁, j₁, h) := by
          refine ⟨rfl, fun ℓ₁ j₁ h hne => ?_⟩; dsimp [z₀, mkL]; simp [hne]
        have hz2 : z₀.2 = y.2 ∧ ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
            (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
            (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) → (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) →
            z₀.1 (l₁, w₁, h) = y.1 (l₁, w₁, h) := by
          refine ⟨hmatch.1, fun l₁ w₁ h hn1 hn2 hn3 hn4 => ?_⟩
          dsimp [z₀, mkL]
          by_cases hlw : (l₁, w₁) = (l, w)
          · rcases Prod.mk.inj hlw with ⟨rfl, rfl⟩
            simp only [↓reduceIte]; fin_cases h <;> rfl
          · simp only [hlw, ↓reduceIte]; exact hmatch.2 l₁ w₁ h hlw hn1 hn2 hn3 hn4
        rw [if_pos hz1, if_pos hz2]
        have ha0 : z₀.1 (l, w, 0) = y.1 (l, w, 0) := by dsimp [z₀, mkL]; simp
        have ha1 : z₀.1 (l, w, 1) = y.1 (l, w, 1) := by dsimp [z₀, mkL]; simp
        have hc1 : z₀.1 (ℓ, g.j₁, 1) = x.1 (ℓ, g.j₁, 1) := by dsimp [z₀, mkL]; simp [h1.symm]
        have hc2 : z₀.1 (ℓ, g.j₂, 1) = x.1 (ℓ, g.j₂, 1) := by dsimp [z₀, mkL]; simp [h2.symm]
        have hc3 : z₀.1 (ℓ', g.j₁, 0) = x.1 (ℓ', g.j₁, 0) := by dsimp [z₀, mkL]; simp [h3.symm]
        have hc4 : z₀.1 (ℓ', g.j₂, 0) = x.1 (ℓ', g.j₂, 0) := by dsimp [z₀, mkL]; simp [h4.symm]
        rw [ha0, ha1, hc1, hc2, hc3, hc4]
      · intro z _ hzne
        by_cases hz1 : x.2 = z.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → x.1 (ℓ₁, j₁, h) = z.1 (ℓ₁, j₁, h)
        · have hz2 : ¬ (z.2 = y.2 ∧ ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
              (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
              (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) → (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) →
              z.1 (l₁, w₁, h) = y.1 (l₁, w₁, h)) := by
            intro hc
            apply hzne
            apply Prod.ext
            · funext ⟨l₁, w₁, h⟩
              dsimp [z₀, mkL]
              by_cases hlw : (l₁, w₁) = (l, w)
              · simp only [hlw, ↓reduceIte]
                have h1' : (l₁, w₁) ≠ (ℓ, g.j₁) := hlw.symm ▸ h1
                have h2' : (l₁, w₁) ≠ (ℓ, g.j₂) := hlw.symm ▸ h2
                have h3' : (l₁, w₁) ≠ (ℓ', g.j₁) := hlw.symm ▸ h3
                have h4' : (l₁, w₁) ≠ (ℓ', g.j₂) := hlw.symm ▸ h4
                have hn1 : (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) :=
                  fun e => h1' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have hn2 : (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) :=
                  fun e => h2' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have hn3 : (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) :=
                  fun e => h3' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have hn4 : (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) :=
                  fun e => h4' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have heq := hc.2 l₁ w₁ h hn1 hn2 hn3 hn4
                rcases Prod.mk.inj hlw with ⟨hl_eq, hw_eq⟩
                rw [← hl_eq, ← hw_eq]
                fin_cases h <;> exact heq
              · simp only [hlw, ↓reduceIte]
                exact (hz1.2 l₁ w₁ h hlw).symm
            · exact hz1.1.symm
          rw [if_neg hz2, mul_zero]
        · rw [if_neg hz1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ z₀) h
    have hrhs :
        (∑ z : ABNSystem n D,
          (if x.2 = z.2 ∧ ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
              (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
              (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) → (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) →
              x.1 (l₁, w₁, h) = z.1 (l₁, w₁, h) then
            (4⁻¹ : ℂ) *
              g.U (x.1 (ℓ', g.j₁, 0), x.1 (ℓ', g.j₂, 0)) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
              star (g.U (z.1 (ℓ', g.j₁, 0), z.1 (ℓ', g.j₂, 0)) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1)))
          else 0) *
          (if z.2 = y.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
              (ℓ₁, j₁) ≠ (l, w) → z.1 (ℓ₁, j₁, h) = y.1 (ℓ₁, j₁, h) then
            p.vec (z.1 (l, w, 0), z.1 (l, w, 1)) * star (p.vec (y.1 (l, w, 0), y.1 (l, w, 1)))
          else 0)) =
        ((4⁻¹ : ℂ) *
          g.U (x.1 (ℓ', g.j₁, 0), x.1 (ℓ', g.j₂, 0)) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
          star (g.U (y.1 (ℓ', g.j₁, 0), y.1 (ℓ', g.j₂, 0)) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))) *
          (p.vec (x.1 (l, w, 0), x.1 (l, w, 1)) * star (p.vec (y.1 (l, w, 0), y.1 (l, w, 1)))) := by
      let z₁ := mkR (x.1 (l, w, 0), x.1 (l, w, 1))
      rw [Finset.sum_eq_single z₁]
      · have hz1 : x.2 = z₁.2 ∧ ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
            (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
            (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) → (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) →
            x.1 (l₁, w₁, h) = z₁.1 (l₁, w₁, h) := by
          refine ⟨hmatch.1, fun l₁ w₁ h hn1 hn2 hn3 hn4 => ?_⟩
          dsimp [z₁, mkR]
          by_cases hlw : (l₁, w₁) = (l, w)
          · rcases Prod.mk.inj hlw with ⟨rfl, rfl⟩
            simp only [↓reduceIte]; fin_cases h <;> rfl
          · simp only [hlw, ↓reduceIte]; exact hmatch.2 l₁ w₁ h hlw hn1 hn2 hn3 hn4
        have hz2 : z₁.2 = y.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → z₁.1 (ℓ₁, j₁, h) = y.1 (ℓ₁, j₁, h) := by
          refine ⟨rfl, fun ℓ₁ j₁ h hne => ?_⟩; dsimp [z₁, mkR]; simp [hne]
        rw [if_pos hz1, if_pos hz2]
        have ha0 : z₁.1 (l, w, 0) = x.1 (l, w, 0) := by dsimp [z₁, mkR]; simp
        have ha1 : z₁.1 (l, w, 1) = x.1 (l, w, 1) := by dsimp [z₁, mkR]; simp
        have hc1 : z₁.1 (ℓ, g.j₁, 1) = y.1 (ℓ, g.j₁, 1) := by dsimp [z₁, mkR]; simp [h1.symm]
        have hc2 : z₁.1 (ℓ, g.j₂, 1) = y.1 (ℓ, g.j₂, 1) := by dsimp [z₁, mkR]; simp [h2.symm]
        have hc3 : z₁.1 (ℓ', g.j₁, 0) = y.1 (ℓ', g.j₁, 0) := by dsimp [z₁, mkR]; simp [h3.symm]
        have hc4 : z₁.1 (ℓ', g.j₂, 0) = y.1 (ℓ', g.j₂, 0) := by dsimp [z₁, mkR]; simp [h4.symm]
        rw [ha0, ha1, hc1, hc2, hc3, hc4]
      · intro z _ hzne
        by_cases hz2 : z.2 = y.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → z.1 (ℓ₁, j₁, h) = y.1 (ℓ₁, j₁, h)
        · have hz1 : ¬ (x.2 = z.2 ∧ ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
              (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
              (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) → (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) →
              x.1 (l₁, w₁, h) = z.1 (l₁, w₁, h)) := by
            intro hc
            apply hzne
            apply Prod.ext
            · funext ⟨l₁, w₁, h⟩
              dsimp [z₁, mkR]
              by_cases hlw : (l₁, w₁) = (l, w)
              · simp only [hlw, ↓reduceIte]
                have h1' : (l₁, w₁) ≠ (ℓ, g.j₁) := hlw.symm ▸ h1
                have h2' : (l₁, w₁) ≠ (ℓ, g.j₂) := hlw.symm ▸ h2
                have h3' : (l₁, w₁) ≠ (ℓ', g.j₁) := hlw.symm ▸ h3
                have h4' : (l₁, w₁) ≠ (ℓ', g.j₂) := hlw.symm ▸ h4
                have hn1 : (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) :=
                  fun e => h1' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have hn2 : (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) :=
                  fun e => h2' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have hn3 : (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) :=
                  fun e => h3' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have hn4 : (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) :=
                  fun e => h4' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have heq := (hc.2 l₁ w₁ h hn1 hn2 hn3 hn4).symm
                rcases Prod.mk.inj hlw with ⟨hl_eq, hw_eq⟩
                rw [← hl_eq, ← hw_eq]
                fin_cases h <;> exact heq
              · simp only [hlw, ↓reduceIte]
                exact hz2.2 l₁ w₁ h hlw
            · exact hz2.1
          rw [if_neg hz1, zero_mul]
        · rw [if_neg hz2, mul_zero]
      · intro h; exact absurd (Finset.mem_univ z₁) h
    rw [hlhs, hrhs, mul_comm]
  · have hl0 : ∀ z : ABNSystem n D,
        (if x.2 = z.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → x.1 (ℓ₁, j₁, h) = z.1 (ℓ₁, j₁, h) then
          p.vec (x.1 (l, w, 0), x.1 (l, w, 1)) * star (p.vec (z.1 (l, w, 0), z.1 (l, w, 1)))
        else 0) *
        (if z.2 = y.2 ∧ ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
            (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
            (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) → (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) →
            z.1 (l₁, w₁, h) = y.1 (l₁, w₁, h) then
          (4⁻¹ : ℂ) *
            g.U (z.1 (ℓ', g.j₁, 0), z.1 (ℓ', g.j₂, 0)) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1)) *
            star (g.U (y.1 (ℓ', g.j₁, 0), y.1 (ℓ', g.j₂, 0)) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))
        else 0) = 0 := by
      intro z
      by_cases hz1 : x.2 = z.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
          (ℓ₁, j₁) ≠ (l, w) → x.1 (ℓ₁, j₁, h) = z.1 (ℓ₁, j₁, h)
      · have hz2 : ¬ (z.2 = y.2 ∧ ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
            (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
            (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) → (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) →
            z.1 (l₁, w₁, h) = y.1 (l₁, w₁, h)) := by
          intro hc
          exact hmatch ⟨hz1.1.trans hc.1, fun l' w' h hlw hn1 hn2 hn3 hn4 =>
            (hz1.2 l' w' h hlw).trans (hc.2 l' w' h hn1 hn2 hn3 hn4)⟩
        rw [if_neg hz2, mul_zero]
      · rw [if_neg hz1, zero_mul]
    have hr0 : ∀ z : ABNSystem n D,
        (if x.2 = z.2 ∧ ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
            (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
            (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) → (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) →
            x.1 (l₁, w₁, h) = z.1 (l₁, w₁, h) then
          (4⁻¹ : ℂ) *
            g.U (x.1 (ℓ', g.j₁, 0), x.1 (ℓ', g.j₂, 0)) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
            star (g.U (z.1 (ℓ', g.j₁, 0), z.1 (ℓ', g.j₂, 0)) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1)))
        else 0) *
        (if z.2 = y.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → z.1 (ℓ₁, j₁, h) = y.1 (ℓ₁, j₁, h) then
          p.vec (z.1 (l, w, 0), z.1 (l, w, 1)) * star (p.vec (y.1 (l, w, 0), y.1 (l, w, 1)))
        else 0) = 0 := by
      intro z
      by_cases hz1 : x.2 = z.2 ∧ ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
          (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
          (l₁, w₁, h) ≠ (ℓ', g.j₁, 0) → (l₁, w₁, h) ≠ (ℓ', g.j₂, 0) →
          x.1 (l₁, w₁, h) = z.1 (l₁, w₁, h)
      · have hz2 : ¬ (z.2 = y.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → z.1 (ℓ₁, j₁, h) = y.1 (ℓ₁, j₁, h)) := by
          intro hc
          exact hmatch ⟨hz1.1.trans hc.1, fun l' w' h hlw hn1 hn2 hn3 hn4 =>
            (hz1.2 l' w' h hn1 hn2 hn3 hn4).trans (hc.2 l' w' h hlw)⟩
        rw [if_neg hz2, mul_zero]
      · rw [if_neg hz1, zero_mul]
    rw [Finset.sum_eq_zero fun z _ => hl0 z, Finset.sum_eq_zero fun z _ => hr0 z]

private theorem abnLambda_mul_comm_bulkChoi {n D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D)
    (g : ABNTwoQubitGate n) {l : Fin D} {w : Fin n}
    (h1 : (l, w) ≠ (ℓ, g.j₁)) (h2 : (l, w) ≠ (ℓ, g.j₂))
    (h3 : (l, w) ≠ (⟨ℓ.1 + 1, hlt⟩, g.j₁)) (h4 : (l, w) ≠ (⟨ℓ.1 + 1, hlt⟩, g.j₂))
    (δ : ℝ) :
    abnLambda l w δ * (1 - abnBulkChoiProj ℓ hlt g) =
      (1 - abnBulkChoiProj ℓ hlt g) * abnLambda l w δ := by
  have hc : abnLambda l w δ * abnBulkChoiProj ℓ hlt g =
      abnBulkChoiProj ℓ hlt g * abnLambda l w δ := by
    unfold abnLambda
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [abnBellProj_mul_comm_bulkChoi ℓ hlt g h1 h2 h3 h4 .bI,
        abnBellProj_mul_comm_bulkChoi ℓ hlt g h1 h2 h3 h4 .bX,
        abnBellProj_mul_comm_bulkChoi ℓ hlt g h1 h2 h3 h4 .bXZ,
        abnBellProj_mul_comm_bulkChoi ℓ hlt g h1 h2 h3 h4 .bZ]
  rw [mul_sub, sub_mul, mul_one, one_mul, hc]

private theorem abnBellProj_mul_comm_finalChoi {n D : ℕ} (ℓ : Fin D)
    (g : ABNTwoQubitGate n) {l : Fin D} {w : Fin n}
    (h1 : (l, w) ≠ (ℓ, g.j₁)) (h2 : (l, w) ≠ (ℓ, g.j₂)) (p : ABNBellLabel) :
    abnBellProj l w p * abnFinalChoiProj ℓ g = abnFinalChoiProj ℓ g * abnBellProj l w p := by
  ext x y
  simp only [Matrix.mul_apply, abnBellProj, abnFinalChoiProj, Matrix.of_apply]
  let mkL : Fin 2 × Fin 2 → ABNSystem n D := fun ab =>
    (fun t => if (t.1, t.2.1) = (l, w) then (if t.2.2 = 0 then ab.1 else ab.2) else x.1 t, x.2)
  let mkR : Fin 2 × Fin 2 → ABNSystem n D := fun ab =>
    (fun t => if (t.1, t.2.1) = (l, w) then (if t.2.2 = 0 then ab.1 else ab.2) else y.1 t, y.2)
  by_cases hmatch : (∀ w' : Fin n, w' ≠ g.j₁ → w' ≠ g.j₂ → x.2 w' = y.2 w') ∧
      ∀ (l' : Fin D) (w' : Fin n) (h : Fin 2),
        (l', w') ≠ (l, w) →
        (l', w', h) ≠ (ℓ, g.j₁, 1) → (l', w', h) ≠ (ℓ, g.j₂, 1) →
        x.1 (l', w', h) = y.1 (l', w', h)
  · have hlhs :
        (∑ z : ABNSystem n D,
          (if x.2 = z.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
              (ℓ₁, j₁) ≠ (l, w) → x.1 (ℓ₁, j₁, h) = z.1 (ℓ₁, j₁, h) then
            p.vec (x.1 (l, w, 0), x.1 (l, w, 1)) * star (p.vec (z.1 (l, w, 0), z.1 (l, w, 1)))
          else 0) *
          (if (∀ w₁ : Fin n, w₁ ≠ g.j₁ → w₁ ≠ g.j₂ → z.2 w₁ = y.2 w₁) ∧
              ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
              (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
              z.1 (l₁, w₁, h) = y.1 (l₁, w₁, h) then
            (4⁻¹ : ℂ) *
              g.U (z.2 g.j₁, z.2 g.j₂) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1)) *
              star (g.U (y.2 g.j₁, y.2 g.j₂) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))
          else 0)) =
        (p.vec (x.1 (l, w, 0), x.1 (l, w, 1)) * star (p.vec (y.1 (l, w, 0), y.1 (l, w, 1)))) *
          ((4⁻¹ : ℂ) *
            g.U (x.2 g.j₁, x.2 g.j₂) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
            star (g.U (y.2 g.j₁, y.2 g.j₂) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))) := by
      let z₀ := mkL (y.1 (l, w, 0), y.1 (l, w, 1))
      rw [Finset.sum_eq_single z₀]
      · have hz1 : x.2 = z₀.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → x.1 (ℓ₁, j₁, h) = z₀.1 (ℓ₁, j₁, h) := by
          refine ⟨rfl, fun ℓ₁ j₁ h hne => ?_⟩; dsimp [z₀, mkL]; simp [hne]
        have hz2 : (∀ w₁ : Fin n, w₁ ≠ g.j₁ → w₁ ≠ g.j₂ → z₀.2 w₁ = y.2 w₁) ∧
            ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
            (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
            z₀.1 (l₁, w₁, h) = y.1 (l₁, w₁, h) := by
          refine ⟨hmatch.1, fun l₁ w₁ h hn1 hn2 => ?_⟩
          dsimp [z₀, mkL]
          by_cases hlw : (l₁, w₁) = (l, w)
          · rcases Prod.mk.inj hlw with ⟨rfl, rfl⟩
            simp only [↓reduceIte]; fin_cases h <;> rfl
          · simp only [hlw, ↓reduceIte]; exact hmatch.2 l₁ w₁ h hlw hn1 hn2
        rw [if_pos hz1, if_pos hz2]
        have ha0 : z₀.1 (l, w, 0) = y.1 (l, w, 0) := by dsimp [z₀, mkL]; simp
        have ha1 : z₀.1 (l, w, 1) = y.1 (l, w, 1) := by dsimp [z₀, mkL]; simp
        have hc1 : z₀.1 (ℓ, g.j₁, 1) = x.1 (ℓ, g.j₁, 1) := by dsimp [z₀, mkL]; simp [h1.symm]
        have hc2 : z₀.1 (ℓ, g.j₂, 1) = x.1 (ℓ, g.j₂, 1) := by dsimp [z₀, mkL]; simp [h2.symm]
        rw [ha0, ha1, hc1, hc2]
      · intro z _ hzne
        by_cases hz1 : x.2 = z.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → x.1 (ℓ₁, j₁, h) = z.1 (ℓ₁, j₁, h)
        · have hz2 : ¬ ((∀ w₁ : Fin n, w₁ ≠ g.j₁ → w₁ ≠ g.j₂ → z.2 w₁ = y.2 w₁) ∧
              ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
              (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
              z.1 (l₁, w₁, h) = y.1 (l₁, w₁, h)) := by
            intro hc
            apply hzne
            apply Prod.ext
            · funext ⟨l₁, w₁, h⟩
              dsimp [z₀, mkL]
              by_cases hlw : (l₁, w₁) = (l, w)
              · simp only [hlw, ↓reduceIte]
                have h1' : (l₁, w₁) ≠ (ℓ, g.j₁) := hlw.symm ▸ h1
                have h2' : (l₁, w₁) ≠ (ℓ, g.j₂) := hlw.symm ▸ h2
                have hn1 : (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) :=
                  fun e => h1' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have hn2 : (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) :=
                  fun e => h2' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have heq := hc.2 l₁ w₁ h hn1 hn2
                rcases Prod.mk.inj hlw with ⟨hl_eq, hw_eq⟩
                rw [← hl_eq, ← hw_eq]
                fin_cases h <;> exact heq
              · simp only [hlw, ↓reduceIte]
                exact (hz1.2 l₁ w₁ h hlw).symm
            · exact hz1.1.symm
          rw [if_neg hz2, mul_zero]
        · rw [if_neg hz1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ z₀) h
    have hrhs :
        (∑ z : ABNSystem n D,
          (if (∀ w₁ : Fin n, w₁ ≠ g.j₁ → w₁ ≠ g.j₂ → x.2 w₁ = z.2 w₁) ∧
              ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
              (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
              x.1 (l₁, w₁, h) = z.1 (l₁, w₁, h) then
            (4⁻¹ : ℂ) *
              g.U (x.2 g.j₁, x.2 g.j₂) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
              star (g.U (z.2 g.j₁, z.2 g.j₂) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1)))
          else 0) *
          (if z.2 = y.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
              (ℓ₁, j₁) ≠ (l, w) → z.1 (ℓ₁, j₁, h) = y.1 (ℓ₁, j₁, h) then
            p.vec (z.1 (l, w, 0), z.1 (l, w, 1)) * star (p.vec (y.1 (l, w, 0), y.1 (l, w, 1)))
          else 0)) =
        ((4⁻¹ : ℂ) *
          g.U (x.2 g.j₁, x.2 g.j₂) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
          star (g.U (y.2 g.j₁, y.2 g.j₂) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))) *
          (p.vec (x.1 (l, w, 0), x.1 (l, w, 1)) * star (p.vec (y.1 (l, w, 0), y.1 (l, w, 1)))) := by
      let z₁ := mkR (x.1 (l, w, 0), x.1 (l, w, 1))
      rw [Finset.sum_eq_single z₁]
      · have hz1 : (∀ w₁ : Fin n, w₁ ≠ g.j₁ → w₁ ≠ g.j₂ → x.2 w₁ = z₁.2 w₁) ∧
            ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
            (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
            x.1 (l₁, w₁, h) = z₁.1 (l₁, w₁, h) := by
          refine ⟨hmatch.1, fun l₁ w₁ h hn1 hn2 => ?_⟩
          dsimp [z₁, mkR]
          by_cases hlw : (l₁, w₁) = (l, w)
          · rcases Prod.mk.inj hlw with ⟨rfl, rfl⟩
            simp only [↓reduceIte]; fin_cases h <;> rfl
          · simp only [hlw, ↓reduceIte]; exact hmatch.2 l₁ w₁ h hlw hn1 hn2
        have hz2 : z₁.2 = y.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → z₁.1 (ℓ₁, j₁, h) = y.1 (ℓ₁, j₁, h) := by
          refine ⟨rfl, fun ℓ₁ j₁ h hne => ?_⟩; dsimp [z₁, mkR]; simp [hne]
        rw [if_pos hz1, if_pos hz2]
        have ha0 : z₁.1 (l, w, 0) = x.1 (l, w, 0) := by dsimp [z₁, mkR]; simp
        have ha1 : z₁.1 (l, w, 1) = x.1 (l, w, 1) := by dsimp [z₁, mkR]; simp
        have hc1 : z₁.1 (ℓ, g.j₁, 1) = y.1 (ℓ, g.j₁, 1) := by dsimp [z₁, mkR]; simp [h1.symm]
        have hc2 : z₁.1 (ℓ, g.j₂, 1) = y.1 (ℓ, g.j₂, 1) := by dsimp [z₁, mkR]; simp [h2.symm]
        rw [ha0, ha1, hc1, hc2]
      · intro z _ hzne
        by_cases hz2 : z.2 = y.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → z.1 (ℓ₁, j₁, h) = y.1 (ℓ₁, j₁, h)
        · have hz1 : ¬ ((∀ w₁ : Fin n, w₁ ≠ g.j₁ → w₁ ≠ g.j₂ → x.2 w₁ = z.2 w₁) ∧
              ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
              (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
              x.1 (l₁, w₁, h) = z.1 (l₁, w₁, h)) := by
            intro hc
            apply hzne
            apply Prod.ext
            · funext ⟨l₁, w₁, h⟩
              dsimp [z₁, mkR]
              by_cases hlw : (l₁, w₁) = (l, w)
              · simp only [hlw, ↓reduceIte]
                have h1' : (l₁, w₁) ≠ (ℓ, g.j₁) := hlw.symm ▸ h1
                have h2' : (l₁, w₁) ≠ (ℓ, g.j₂) := hlw.symm ▸ h2
                have hn1 : (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) :=
                  fun e => h1' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have hn2 : (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) :=
                  fun e => h2' (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
                have heq := (hc.2 l₁ w₁ h hn1 hn2).symm
                rcases Prod.mk.inj hlw with ⟨hl_eq, hw_eq⟩
                rw [← hl_eq, ← hw_eq]
                fin_cases h <;> exact heq
              · simp only [hlw, ↓reduceIte]
                exact hz2.2 l₁ w₁ h hlw
            · exact hz2.1
          rw [if_neg hz1, zero_mul]
        · rw [if_neg hz2, mul_zero]
      · intro h; exact absurd (Finset.mem_univ z₁) h
    rw [hlhs, hrhs, mul_comm]
  · have hl0 : ∀ z : ABNSystem n D,
        (if x.2 = z.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → x.1 (ℓ₁, j₁, h) = z.1 (ℓ₁, j₁, h) then
          p.vec (x.1 (l, w, 0), x.1 (l, w, 1)) * star (p.vec (z.1 (l, w, 0), z.1 (l, w, 1)))
        else 0) *
        (if (∀ w₁ : Fin n, w₁ ≠ g.j₁ → w₁ ≠ g.j₂ → z.2 w₁ = y.2 w₁) ∧
            ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
            (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
            z.1 (l₁, w₁, h) = y.1 (l₁, w₁, h) then
          (4⁻¹ : ℂ) *
            g.U (z.2 g.j₁, z.2 g.j₂) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1)) *
            star (g.U (y.2 g.j₁, y.2 g.j₂) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))
        else 0) = 0 := by
      intro z
      by_cases hz1 : x.2 = z.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
          (ℓ₁, j₁) ≠ (l, w) → x.1 (ℓ₁, j₁, h) = z.1 (ℓ₁, j₁, h)
      · have hz2 : ¬ ((∀ w₁ : Fin n, w₁ ≠ g.j₁ → w₁ ≠ g.j₂ → z.2 w₁ = y.2 w₁) ∧
            ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
            (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
            z.1 (l₁, w₁, h) = y.1 (l₁, w₁, h)) := by
          intro hc
          exact hmatch ⟨fun w' h1' h2' => (congrFun hz1.1 w').trans (hc.1 w' h1' h2'),
            fun l' w' h hlw hn1 hn2 => (hz1.2 l' w' h hlw).trans (hc.2 l' w' h hn1 hn2)⟩
        rw [if_neg hz2, mul_zero]
      · rw [if_neg hz1, zero_mul]
    have hr0 : ∀ z : ABNSystem n D,
        (if (∀ w₁ : Fin n, w₁ ≠ g.j₁ → w₁ ≠ g.j₂ → x.2 w₁ = z.2 w₁) ∧
            ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
            (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
            x.1 (l₁, w₁, h) = z.1 (l₁, w₁, h) then
          (4⁻¹ : ℂ) *
            g.U (x.2 g.j₁, x.2 g.j₂) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
            star (g.U (z.2 g.j₁, z.2 g.j₂) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1)))
        else 0) *
        (if z.2 = y.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → z.1 (ℓ₁, j₁, h) = y.1 (ℓ₁, j₁, h) then
          p.vec (z.1 (l, w, 0), z.1 (l, w, 1)) * star (p.vec (y.1 (l, w, 0), y.1 (l, w, 1)))
        else 0) = 0 := by
      intro z
      by_cases hz1 : (∀ w₁ : Fin n, w₁ ≠ g.j₁ → w₁ ≠ g.j₂ → x.2 w₁ = z.2 w₁) ∧
          ∀ (l₁ : Fin D) (w₁ : Fin n) (h : Fin 2),
          (l₁, w₁, h) ≠ (ℓ, g.j₁, 1) → (l₁, w₁, h) ≠ (ℓ, g.j₂, 1) →
          x.1 (l₁, w₁, h) = z.1 (l₁, w₁, h)
      · have hz2 : ¬ (z.2 = y.2 ∧ ∀ (ℓ₁ : Fin D) (j₁ : Fin n) (h : Fin 2),
            (ℓ₁, j₁) ≠ (l, w) → z.1 (ℓ₁, j₁, h) = y.1 (ℓ₁, j₁, h)) := by
          intro hc
          exact hmatch ⟨fun w' h1' h2' => (hz1.1 w' h1' h2').trans (congrFun hc.1 w'),
            fun l' w' h hlw hn1 hn2 => (hz1.2 l' w' h hn1 hn2).trans (hc.2 l' w' h hlw)⟩
        rw [if_neg hz2, mul_zero]
      · rw [if_neg hz1, zero_mul]
    rw [Finset.sum_eq_zero fun z _ => hl0 z, Finset.sum_eq_zero fun z _ => hr0 z]

private theorem abnLambda_mul_comm_finalChoi {n D : ℕ} (ℓ : Fin D)
    (g : ABNTwoQubitGate n) {l : Fin D} {w : Fin n}
    (h1 : (l, w) ≠ (ℓ, g.j₁)) (h2 : (l, w) ≠ (ℓ, g.j₂)) (δ : ℝ) :
    abnLambda l w δ * (1 - abnFinalChoiProj ℓ g) =
      (1 - abnFinalChoiProj ℓ g) * abnLambda l w δ := by
  have hc : abnLambda l w δ * abnFinalChoiProj ℓ g =
      abnFinalChoiProj ℓ g * abnLambda l w δ := by
    unfold abnLambda
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [abnBellProj_mul_comm_finalChoi ℓ g h1 h2 .bI,
        abnBellProj_mul_comm_finalChoi ℓ g h1 h2 .bX,
        abnBellProj_mul_comm_finalChoi ℓ g h1 h2 .bXZ,
        abnBellProj_mul_comm_finalChoi ℓ g h1 h2 .bZ]
  rw [mul_sub, sub_mul, mul_one, one_mul, hc]

private theorem abnLambdaList_mul_comm {n D : ℕ} (δ : ℝ) (M : ABNMat n D) :
    ∀ (L : List (Fin D × Fin n)),
      (∀ loc ∈ L, abnLambda loc.1 loc.2 δ * M = M * abnLambda loc.1 loc.2 δ) →
      abnLambdaList δ L * M = M * abnLambdaList δ L
  | [], _ => by simp [abnLambdaList]
  | loc :: Ls, hcomm => by
      simp only [abnLambdaList, List.map_cons, List.prod_cons, Matrix.mul_assoc]
      have htail := abnLambdaList_mul_comm δ M Ls
        (fun loc' h' => hcomm loc' (List.mem_cons_of_mem loc h'))
      change abnLambda loc.1 loc.2 δ * (abnLambdaList δ Ls * M) =
        M * (abnLambda loc.1 loc.2 δ * abnLambdaList δ Ls)
      rw [htail, ← Matrix.mul_assoc, hcomm loc List.mem_cons_self, Matrix.mul_assoc]

/-- Two `abnLambdaList` products with the same nodup support finset `S` are equal. -/
private theorem abnLambdaList_perm_eq {n D : ℕ} (δ : ℝ)
    {L₁ L₂ : List (Fin D × Fin n)} (hperm : L₁.Perm L₂) :
    abnLambdaList δ L₁ = abnLambdaList δ L₂ := by
  have hcomm_insert : ∀ (a : Fin D × Fin n) (L : List (Fin D × Fin n)),
      a ∉ L → ∀ b ∈ L, abnLambda a.1 a.2 δ * abnLambda b.1 b.2 δ =
        abnLambda b.1 b.2 δ * abnLambda a.1 a.2 δ := by
    intro a L hnot b hb
    have hne : a ≠ b := fun h => hnot (h ▸ hb)
    exact abnLambda_mul_comm_of_ne hne δ
  -- Easier: all `abnLambda` matrices commute unconditionally (`abnLambda a * abnLambda b = abnLambda b * abnLambda a`)!
  have hall_comm : ∀ a b : Fin D × Fin n,
      abnLambda a.1 a.2 δ * abnLambda b.1 b.2 δ = abnLambda b.1 b.2 δ * abnLambda a.1 a.2 δ := by
    intro a b
    by_cases h : a = b
    · subst h; rfl
    · exact abnLambda_mul_comm_of_ne h δ
  unfold abnLambdaList
  induction hperm with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.prod_cons, ih]
  | swap x y L =>
      simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, hall_comm x y]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem abnLambdaList_compl_mul_set {n D : ℕ} (δ : ℝ)
    (L_S : List (Fin D × Fin n)) (hnd : L_S.Nodup) :
    abnLambdaList δ ((Finset.univ \ L_S.toFinset).toList) * abnLambdaList δ L_S =
      abnLambdaUniv δ := by
  have hmul : abnLambdaList δ ((Finset.univ \ L_S.toFinset).toList) * abnLambdaList δ L_S =
      abnLambdaList δ ((Finset.univ \ L_S.toFinset).toList ++ L_S) := by
    simp [abnLambdaList, List.map_append, List.prod_append]
  rw [hmul]
  unfold abnLambdaUniv
  apply abnLambdaList_perm_eq
  refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun loc => ?_
  · rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, hnd, fun a ha b hb hab => ?_⟩
    subst hab
    have hm1 := Finset.mem_toList.mp ha
    have hm2 : a ∈ L_S.toFinset := List.mem_toFinset.mpr hb
    exact (Finset.mem_sdiff.mp hm1).2 hm2
  · simp only [List.mem_append, Finset.mem_toList, Finset.mem_sdiff, List.mem_toFinset,
      Finset.mem_univ, true_and]
    tauto

/-- Exact kernel equivalence between deformed `ABN24` checks (`0 < δ`) and undeformed projectors
applied to `abnLambdaUniv δ *ᵥ Φ`. -/
theorem abnCheck_ker_iff_lambdaUniv {n D : ℕ} (hD : 0 < D) {δ : ℝ} (hδ : 0 < δ)
    (Φ : ABNVec n D) :
    (∀ j : Fin n,
      abnSingleInTerm hD j δ *ᵥ Φ = 0 ↔
        (Matrix.diagonal (fun x : ABNSystem n D => if x.1 (⟨0, hD⟩, j, 0) = 1 then (1 : ℂ) else 0) :
          ABNMat n D) *ᵥ (abnLambdaUniv δ *ᵥ Φ) = 0) ∧
    (∀ (ℓ : Fin D) (hlt : ℓ.1 + 1 < D) (g : ABNTwoQubitGate n),
      g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ →
      (abnGatePropTerm ℓ g δ *ᵥ Φ = 0 ↔
        (1 - abnBulkChoiProj ℓ hlt g) *ᵥ (abnLambdaUniv δ *ᵥ Φ) = 0)) ∧
    (∀ (ℓ : Fin D), ¬ (ℓ.1 + 1 < D) → ∀ (g : ABNTwoQubitGate n),
      g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ →
      (abnGatePropTerm ℓ g δ *ᵥ Φ = 0 ↔
        (1 - abnFinalChoiProj ℓ g) *ᵥ (abnLambdaUniv δ *ᵥ Φ) = 0)) := by
  have hsq_ker : ∀ (M : ABNMat n D), (Mᴴ * M) *ᵥ Φ = 0 ↔ M *ᵥ Φ = 0 := by
    intro M
    refine ⟨fun h => ?_, fun h => by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
    have hexp : expVal (Mᴴ * M) Φ = 0 := by unfold expVal; rw [h, dotProduct_zero, Complex.zero_re]
    rw [expVal_conjTranspose_mul_self] at hexp
    funext x
    have hx0 : ‖(M *ᵥ Φ) x‖ ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun y _ => sq_nonneg ‖(M *ᵥ Φ) y‖) (Finset.mem_univ x)).trans
          hexp.le)
        (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    let ℓ0 : Fin D := ⟨0, hD⟩
    let P1 : ABNMat n D := Matrix.diagonal fun x => if x.1 (ℓ0, j, 0) = 1 then 1 else 0
    rw [show abnSingleInTerm hD j δ = (P1 * abnLambda ℓ0 j δ)ᴴ * (P1 * abnLambda ℓ0 j δ) from
      abnInTerm_eq_sq ℓ0 j δ, hsq_ker]
    let L_S : List (Fin D × Fin n) := [(ℓ0, j)]
    let L_c := (Finset.univ \ L_S.toFinset).toList
    rw [← abnLambdaList_mulVec_eq_zero_iff hδ.ne' L_c ((P1 * abnLambda ℓ0 j δ) *ᵥ Φ)]
    have hcomm : abnLambdaList δ L_c * P1 = P1 * abnLambdaList δ L_c := by
      refine abnLambdaList_mul_comm δ P1 L_c fun loc hloc => ?_
      have hm := Finset.mem_sdiff.mp (Finset.mem_toList.mp hloc)
      have hne : loc ≠ (ℓ0, j) := fun h => hm.2 (List.mem_toFinset.mpr (by simp [L_S, h]))
      exact abnLambda_mul_comm_inProj ℓ0 j hne δ
    have hLS : abnLambdaList δ L_S = abnLambda ℓ0 j δ := by simp [abnLambdaList, L_S]
    have hprod : abnLambdaList δ L_c * (P1 * abnLambda ℓ0 j δ) = P1 * abnLambdaUniv δ := by
      rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, ← hLS,
        abnLambdaList_compl_mul_set δ L_S (by simp [L_S])]
    rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec]
  · intro ℓ hlt g hU
    let ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
    let Λ₄ := abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ * abnLambda ℓ' g.j₁ δ * abnLambda ℓ' g.j₂ δ
    let M := (1 - abnBulkChoiProj ℓ hlt g) * Λ₄
    rw [abnGatePropTerm_of_lt_eq_sq ℓ hlt g hU δ, hsq_ker]
    let L_S : List (Fin D × Fin n) := [(ℓ, g.j₁), (ℓ, g.j₂), (ℓ', g.j₁), (ℓ', g.j₂)]
    have hll' : ℓ ≠ ℓ' := fun h => by have := congrArg Fin.val h; dsimp [ℓ'] at this; omega
    have hnd : L_S.Nodup := by
      dsimp [L_S]
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => g.hne (Prod.mk.inj h).2, fun h => hll' (Prod.mk.inj h).1,
          fun h => hll' (Prod.mk.inj h).1⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hll' (Prod.mk.inj h).1, fun h => hll' (Prod.mk.inj h).1⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact fun h => g.hne (Prod.mk.inj h).2
    let L_c := (Finset.univ \ L_S.toFinset).toList
    rw [← abnLambdaList_mulVec_eq_zero_iff hδ.ne' L_c (((1 - abnBulkChoiProj ℓ hlt g) * Λ₄) *ᵥ Φ)]
    have hcomm : abnLambdaList δ L_c * (1 - abnBulkChoiProj ℓ hlt g) =
        (1 - abnBulkChoiProj ℓ hlt g) * abnLambdaList δ L_c := by
      refine abnLambdaList_mul_comm δ _ L_c fun loc hloc => ?_
      have hm := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hloc)).2
      rw [List.mem_toFinset] at hm
      dsimp [L_S] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      exact abnLambda_mul_comm_bulkChoi ℓ hlt g hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 δ
    have hLS : abnLambdaList δ L_S = Λ₄ := by
      simp [abnLambdaList, L_S, Λ₄, Matrix.mul_assoc]
    have hprod : abnLambdaList δ L_c * ((1 - abnBulkChoiProj ℓ hlt g) * Λ₄) =
        (1 - abnBulkChoiProj ℓ hlt g) * abnLambdaUniv δ := by
      rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, ← hLS,
        abnLambdaList_compl_mul_set δ L_S hnd]
    rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec]
  · intro ℓ hnlt g hU
    let Λ₂ := abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ
    rw [abnGatePropTerm_of_not_lt_eq_sq ℓ hnlt g hU δ, hsq_ker]
    let L_S : List (Fin D × Fin n) := [(ℓ, g.j₁), (ℓ, g.j₂)]
    have hnd : L_S.Nodup := by
      dsimp [L_S]
      rw [List.nodup_cons]
      exact ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => g.hne (Prod.mk.inj h).2,
        List.nodup_singleton _⟩
    let L_c := (Finset.univ \ L_S.toFinset).toList
    rw [← abnLambdaList_mulVec_eq_zero_iff hδ.ne' L_c (((1 - abnFinalChoiProj ℓ g) * Λ₂) *ᵥ Φ)]
    have hcomm : abnLambdaList δ L_c * (1 - abnFinalChoiProj ℓ g) =
        (1 - abnFinalChoiProj ℓ g) * abnLambdaList δ L_c := by
      refine abnLambdaList_mul_comm δ _ L_c fun loc hloc => ?_
      have hm := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hloc)).2
      rw [List.mem_toFinset] at hm
      dsimp [L_S] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      exact abnLambda_mul_comm_finalChoi ℓ g hm.1 hm.2 δ
    have hLS : abnLambdaList δ L_S = Λ₂ := by
      simp [abnLambdaList, L_S, Λ₂]
    have hprod : abnLambdaList δ L_c * ((1 - abnFinalChoiProj ℓ g) * Λ₂) =
        (1 - abnFinalChoiProj ℓ g) * abnLambdaUniv δ := by
      rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, ← hLS,
        abnLambdaList_compl_mul_set δ L_S hnd]
    rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec]

/-! ### Zero Energy of `abnCustomPEPSVec` and Converse Injective-PEPS Kernel Theorem -/

private theorem abnRawStepHistory_eq_zero_of_init_zero {n D : ℕ}
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ) (ξ : ABNOut n → ℂ) (b : ABNBulk n D)
    (hD : 0 < D) (h0 : ξ (fun j => b (⟨0, hD⟩, j, 0)) = 0) :
    ∀ (k : ℕ) (hk : k + 1 ≤ D) (z : ABNOut n),
      abnRawStepHistory W ξ k hk b z = 0
  | 0, _, _ => by unfold abnRawStepHistory; rw [h0, mul_zero]
  | k + 1, hk, z => by
      unfold abnRawStepHistory
      rw [abnRawStepHistory_eq_zero_of_init_zero W ξ b hD h0 k (Nat.le_of_succ_le hk), mul_zero]

private theorem abnRawStepHistory_congr_bulk {n D : ℕ}
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ) (ξ : ABNOut n → ℂ) :
    ∀ (k : ℕ) (hk : k + 1 ≤ D) {b₁ b₂ : ABNBulk n D} (z : ABNOut n),
      (∀ (l : Fin D) (w : Fin n) (h : Fin 2), l.1 ≤ k → b₁ (l, w, h) = b₂ (l, w, h)) →
      abnRawStepHistory W ξ k hk b₁ z = abnRawStepHistory W ξ k hk b₂ z
  | 0, hk, b₁, b₂, z, heq => by
      unfold abnRawStepHistory
      have h1 : (fun j => b₁ (⟨0, hk⟩, j, 1)) = (fun j => b₂ (⟨0, hk⟩, j, 1)) :=
        funext fun j => heq ⟨0, hk⟩ j 1 (le_refl 0)
      have h0 : (fun j => b₁ (⟨0, hk⟩, j, 0)) = (fun j => b₂ (⟨0, hk⟩, j, 0)) :=
        funext fun j => heq ⟨0, hk⟩ j 0 (le_refl 0)
      rw [h1, h0]
  | k + 1, hk, b₁, b₂, z, heq => by
      unfold abnRawStepHistory
      have h1 : (fun j => b₁ (⟨k + 1, hk⟩, j, 1)) = (fun j => b₂ (⟨k + 1, hk⟩, j, 1)) :=
        funext fun j => heq ⟨k + 1, hk⟩ j 1 (le_refl _)
      have h0 : (fun j => b₁ (⟨k + 1, hk⟩, j, 0)) = (fun j => b₂ (⟨k + 1, hk⟩, j, 0)) :=
        funext fun j => heq ⟨k + 1, hk⟩ j 0 (le_refl _)
      rw [h1, h0, abnRawStepHistory_congr_bulk W ξ k (Nat.le_of_succ_le hk) _
        (fun l w h hle => heq l w h (Nat.le_succ_of_le hle))]

/-- Two-pair single-gate Choi projection identity for any matrix `M = R * abnGateUnitary g` with
`ActsOutsidePair g.j₁ g.j₂ R` and `g.U ∈ unitaryGroup`. -/
private theorem singleGate_choi_contract {n : ℕ} (g : ABNTwoQubitGate n)
    (hU : g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    {M R : Matrix (ABNOut n) (ABNOut n) ℂ}
    (hR : ActsOutsidePair g.j₁ g.j₂ R) (hM : M = R * abnGateUnitary g)
    (u v : ABNOut n) :
    (4⁻¹ : ℂ) * g.U (u g.j₁, u g.j₂) (v g.j₁, v g.j₂) *
      (∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
        star (g.U c a) * M (setOnPair g.j₁ g.j₂ u c) (setOnPair g.j₁ g.j₂ v a)) =
    M u v := by
  have hzero_set : ∀ (x : ABNOut n) (ab : Fin 2 × Fin 2),
      zeroOnPair g.j₁ g.j₂ (setOnPair g.j₁ g.j₂ x ab) = zeroOnPair g.j₁ g.j₂ x := by
    intro x ab
    funext w
    unfold zeroOnPair setOnPair
    by_cases h1 : w = g.j₁ <;> by_cases h2 : w = g.j₂ <;> simp [h1, h2]
  have hset_j1 : ∀ (x : ABNOut n) (ab : Fin 2 × Fin 2), (setOnPair g.j₁ g.j₂ x ab) g.j₁ = ab.1 := by
    intro x ab; simp [setOnPair]
  have hset_j2 : ∀ (x : ABNOut n) (ab : Fin 2 × Fin 2), (setOnPair g.j₁ g.j₂ x ab) g.j₂ = ab.2 := by
    intro x ab; simp [setOnPair, g.hne.symm]
  subst hM
  have hentry : ∀ c a : Fin 2 × Fin 2,
      (R * abnGateUnitary g) (setOnPair g.j₁ g.j₂ u c) (setOnPair g.j₁ g.j₂ v a) =
      R (zeroOnPair g.j₁ g.j₂ u) (zeroOnPair g.j₁ g.j₂ v) * g.U c a := by
    intro c a
    rw [(actsOutsidePair_mul_abnGateUnitary_entry g hR _ _).2, hzero_set, hzero_set,
      hset_j1, hset_j2, hset_j1, hset_j2]
    simp only [Prod.mk.eta, mul_comm]
  simp_rw [hentry]
  have hfactor :
      (∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
        star (g.U c a) * (R (zeroOnPair g.j₁ g.j₂ u) (zeroOnPair g.j₁ g.j₂ v) * g.U c a)) =
      R (zeroOnPair g.j₁ g.j₂ u) (zeroOnPair g.j₁ g.j₂ v) *
        (∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2, star (g.U c a) * g.U c a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hfactor, sum_unitary_norm_sq_four hU, (actsOutsidePair_mul_abnGateUnitary_entry g hR u v).2]
  ring

/-- Initialization check `abnSingleInTerm hD j δ` annihilates `abnCustomPEPSVec W δ ξ` whenever
`0 < δ`, `j.1 < a`, and `ABNInitValid a ξ`. -/
theorem abnSingleInTerm_mulVec_abnCustomPEPSVec_eq_zero {n D : ℕ} (hD : 0 < D)
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ) {δ : ℝ} (hδ : 0 < δ)
    {a : ℕ} {ξ : ABNOut n → ℂ} (hξ : ABNInitValid a ξ)
    {j : Fin n} (hj : j.1 < a) :
    abnSingleInTerm hD j δ *ᵥ abnCustomPEPSVec W δ ξ = 0 := by
  rw [(abnCheck_ker_iff_lambdaUniv hD hδ _).1 j,
    abnLambdaUniv_mulVec_abnCustomPEPSVec hD W δ ξ, Matrix.mulVec_smul]
  suffices h0 : (Matrix.diagonal
      (fun x : ABNSystem n D => if x.1 (⟨0, hD⟩, j, 0) = 1 then (1 : ℂ) else 0) : ABNMat n D) *ᵥ
      abnRawHistoryVec W hD ξ = 0 by
    rw [h0, smul_zero]
  funext ⟨b, y⟩
  rw [Matrix.mulVec_diagonal, Pi.zero_apply]
  split_ifs with hb1
  · rw [one_mul]
    unfold abnRawHistoryVec
    refine abnRawStepHistory_eq_zero_of_init_zero W ξ b hD ?_ _ _ y
    refine hξ _ ⟨j, hj, ?_⟩
    dsimp only at hb1 ⊢
    rw [hb1]; decide
  · ring

private def abnRawPrevFactor {n D : ℕ} (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (ξ : ABNOut n → ℂ) (b : ABNBulk n D) : ∀ (k : ℕ), k + 1 ≤ D → ℂ
  | 0, hk => ξ (fun j => b (⟨0, hk⟩, j, 0))
  | m + 1, hk =>
      abnRawStepHistory W ξ m (Nat.le_of_succ_le hk) b (fun j => b (⟨m + 1, hk⟩, j, 0))

private theorem abnRawStepHistory_eq_mul_prev {n D : ℕ}
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ) (ξ : ABNOut n → ℂ)
    (k : ℕ) (hk : k + 1 ≤ D) (b : ABNBulk n D) (z : ABNOut n) :
    abnRawStepHistory W ξ k hk b z =
      W ⟨k, hk⟩ z (fun j => b (⟨k, hk⟩, j, 1)) * abnRawPrevFactor W ξ b k hk := by
  cases k <;> rfl

private theorem abnRawPrevFactor_congr_bulk {n D : ℕ}
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ) (ξ : ABNOut n → ℂ)
    {b₁ b₂ : ABNBulk n D} (k : ℕ) (hk : k + 1 ≤ D)
    (heq : ∀ (l : Fin D) (w : Fin n) (h : Fin 2),
      l.1 < k ∨ (l.1 = k ∧ h = 0) → b₁ (l, w, h) = b₂ (l, w, h)) :
    abnRawPrevFactor W ξ b₁ k hk = abnRawPrevFactor W ξ b₂ k hk := by
  cases k with
  | zero =>
      dsimp [abnRawPrevFactor]
      congr 1; funext j
      exact heq ⟨0, hk⟩ j 0 (Or.inr ⟨rfl, rfl⟩)
  | succ m =>
      dsimp [abnRawPrevFactor]
      have h0 : (fun j => b₁ (⟨m + 1, hk⟩, j, 0)) = (fun j => b₂ (⟨m + 1, hk⟩, j, 0)) :=
        funext fun j => heq ⟨m + 1, hk⟩ j 0 (Or.inr ⟨rfl, rfl⟩)
      rw [h0]
      exact abnRawStepHistory_congr_bulk W ξ m (Nat.le_of_succ_le hk) _
        fun l w h hle => heq l w h (Or.inl (Nat.lt_succ_of_le hle))

private theorem setBulkChoi_eval {n D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D)
    (g : ABNTwoQubitGate n) (x : ABNSystem n D) (c a : Fin 2 × Fin 2) :
    (setBulkChoi ℓ hlt g x (c, a)).1 (⟨ℓ.1 + 1, hlt⟩, g.j₁, 0) = c.1 ∧
    (setBulkChoi ℓ hlt g x (c, a)).1 (⟨ℓ.1 + 1, hlt⟩, g.j₂, 0) = c.2 ∧
    (setBulkChoi ℓ hlt g x (c, a)).1 (ℓ, g.j₁, 1) = a.1 ∧
    (setBulkChoi ℓ hlt g x (c, a)).1 (ℓ, g.j₂, 1) = a.2 := by
  have hll' : ℓ ≠ ⟨ℓ.1 + 1, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have hn12 : (ℓ, g.j₂, (1 : Fin 2)) ≠ (ℓ, g.j₁, 1) :=
    fun h => g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  have hn13 : ((⟨ℓ.1 + 1, hlt⟩ : Fin D), g.j₁, (0 : Fin 2)) ≠ (ℓ, g.j₁, 1) :=
    fun h => hll' (Prod.mk.inj h).1.symm
  have hn23 : ((⟨ℓ.1 + 1, hlt⟩ : Fin D), g.j₁, (0 : Fin 2)) ≠ (ℓ, g.j₂, 1) :=
    fun h => hll' (Prod.mk.inj h).1.symm
  have hn14 : ((⟨ℓ.1 + 1, hlt⟩ : Fin D), g.j₂, (0 : Fin 2)) ≠ (ℓ, g.j₁, 1) :=
    fun h => hll' (Prod.mk.inj h).1.symm
  have hn24 : ((⟨ℓ.1 + 1, hlt⟩ : Fin D), g.j₂, (0 : Fin 2)) ≠ (ℓ, g.j₂, 1) :=
    fun h => hll' (Prod.mk.inj h).1.symm
  have hn34 : ((⟨ℓ.1 + 1, hlt⟩ : Fin D), g.j₂, (0 : Fin 2)) ≠ (⟨ℓ.1 + 1, hlt⟩, g.j₁, 0) :=
    fun h => g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold setBulkChoi; simp only [hn13, hn23, ↓reduceIte]
  · unfold setBulkChoi; simp only [hn14, hn24, hn34, ↓reduceIte]
  · unfold setBulkChoi; simp only [↓reduceIte]
  · unfold setBulkChoi; simp only [hn12, ↓reduceIte]

private theorem setBulkChoi_injective {n D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D)
    (g : ABNTwoQubitGate n) (x : ABNSystem n D) :
    Function.Injective (fun ca => setBulkChoi ℓ hlt g x ca) := by
  rintro ⟨c₁, a₁⟩ ⟨c₂, a₂⟩ heq
  rcases setBulkChoi_eval ℓ hlt g x c₁ a₁ with ⟨e1, e2, e3, e4⟩
  rcases setBulkChoi_eval ℓ hlt g x c₂ a₂ with ⟨f1, f2, f3, f4⟩
  have h1 : c₁.1 = c₂.1 := e1.symm.trans ((congrFun (congrArg Prod.fst heq) _).trans f1)
  have h2 : c₁.2 = c₂.2 := e2.symm.trans ((congrFun (congrArg Prod.fst heq) _).trans f2)
  have h3 : a₁.1 = a₂.1 := e3.symm.trans ((congrFun (congrArg Prod.fst heq) _).trans f3)
  have h4 : a₁.2 = a₂.2 := e4.symm.trans ((congrFun (congrArg Prod.fst heq) _).trans f4)
  exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)

private theorem setBulkChoi_slice_upper0 {n D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D)
    (g : ABNTwoQubitGate n) (x : ABNSystem n D) (c a : Fin 2 × Fin 2) :
    (fun j => (setBulkChoi ℓ hlt g x (c, a)).1 (⟨ℓ.1 + 1, hlt⟩, j, 0)) =
      setOnPair g.j₁ g.j₂ (fun j => x.1 (⟨ℓ.1 + 1, hlt⟩, j, 0)) c := by
  funext j
  rcases setBulkChoi_eval ℓ hlt g x c a with ⟨e1, e2, _, _⟩
  by_cases hj1 : j = g.j₁
  · subst hj1; rw [e1]; simp [setOnPair]
  · by_cases hj2 : j = g.j₂
    · subst hj2; rw [e2]; simp [setOnPair, g.hne.symm]
    · have hll' : ℓ ≠ ⟨ℓ.1 + 1, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [setBulkChoi_fst_of_ne ℓ hlt g x (c, a) (⟨ℓ.1 + 1, hlt⟩, j, 0)
        (fun h => hll' (Prod.mk.inj h).1.symm)
        (fun h => hll' (Prod.mk.inj h).1.symm)
        (fun h => hj1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        (fun h => hj2 (Prod.mk.inj (Prod.mk.inj h).2).1)]
      simp [setOnPair, hj1, hj2]

private theorem setBulkChoi_slice_lower1 {n D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D)
    (g : ABNTwoQubitGate n) (x : ABNSystem n D) (c a : Fin 2 × Fin 2) :
    (fun j => (setBulkChoi ℓ hlt g x (c, a)).1 (ℓ, j, 1)) =
      setOnPair g.j₁ g.j₂ (fun j => x.1 (ℓ, j, 1)) a := by
  funext j
  rcases setBulkChoi_eval ℓ hlt g x c a with ⟨_, _, e3, e4⟩
  by_cases hj1 : j = g.j₁
  · subst hj1; rw [e3]; simp [setOnPair]
  · by_cases hj2 : j = g.j₂
    · subst hj2; rw [e4]; simp [setOnPair, g.hne.symm]
    · have hll' : ℓ ≠ ⟨ℓ.1 + 1, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [setBulkChoi_fst_of_ne ℓ hlt g x (c, a) (ℓ, j, 1)
        (fun h => hj1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        (fun h => hj2 (Prod.mk.inj (Prod.mk.inj h).2).1)
        (fun h => hll' (Prod.mk.inj h).1)
        (fun h => hll' (Prod.mk.inj h).1)]
      simp [setOnPair, hj1, hj2]

private theorem sum16_pull_three (A B C : ℂ) (u f : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ) :
    A * (∑ c, ∑ a, u c a * (B * f c a * C)) =
      B * (A * (∑ c, ∑ a, u c a * f c a)) * C := by
  symm
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

private theorem sum16_pull_two (A B : ℂ) (u f : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ) :
    A * (∑ c, ∑ a, u c a * (B * f c a)) =
      B * (A * (∑ c, ∑ a, u c a * f c a)) := by
  have h := sum16_pull_three A B 1 u f
  simpa only [mul_one] using h

/-- Unified Gate-Propagation Zero-Energy Theorem for `abnCustomPEPSVec W δ ξ`:
for ANY layer `ℓ : Fin D` and ANY gate `g` with `g.U ∈ unitaryGroup`, whenever
`W ℓ = R * abnGateUnitary g` for some `R` satisfying `ActsOutsidePair g.j₁ g.j₂ R`,
`abnGatePropTerm ℓ g δ *ᵥ abnCustomPEPSVec W δ ξ = 0`. -/
theorem abnGatePropTerm_mulVec_abnCustomPEPSVec_eq_zero {n D : ℕ} (hD : 0 < D)
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ) {δ : ℝ} (hδ : 0 < δ)
    (ξ : ABNOut n → ℂ) (ℓ : Fin D) (g : ABNTwoQubitGate n)
    (hU : g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    {R : Matrix (ABNOut n) (ABNOut n) ℂ}
    (hR : ActsOutsidePair g.j₁ g.j₂ R) (hWℓ : W ℓ = R * abnGateUnitary g) :
    abnGatePropTerm ℓ g δ *ᵥ abnCustomPEPSVec W δ ξ = 0 := by
  by_cases hlt : ℓ.1 + 1 < D
  · rw [(abnCheck_ker_iff_lambdaUniv hD hδ _).2.1 ℓ hlt g hU,
      abnLambdaUniv_mulVec_abnCustomPEPSVec hD W δ ξ, Matrix.mulVec_smul]
    suffices h0 : (1 - abnBulkChoiProj ℓ hlt g) *ᵥ abnRawHistoryVec W hD ξ = 0 by
      rw [h0, smul_zero]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    symm
    funext x
    have hll' : ℓ ≠ ⟨ℓ.1 + 1, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hsum16 : (abnBulkChoiProj ℓ hlt g *ᵥ abnRawHistoryVec W hD ξ) x =
        (4⁻¹ : ℂ) *
          g.U (x.1 (⟨ℓ.1 + 1, hlt⟩, g.j₁, 0), x.1 (⟨ℓ.1 + 1, hlt⟩, g.j₂, 0))
              (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
          ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
            star (g.U c a) * abnRawHistoryVec W hD ξ (setBulkChoi ℓ hlt g x (c, a)) := by
      simp only [Matrix.mulVec, dotProduct, abnBulkChoiProj, Matrix.of_apply]
      rw [sum_univ_of_injective_support (setBulkChoi_injective ℓ hlt g x)]
      · rw [Fintype.sum_prod_type, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
        have hcond : x.2 = (setBulkChoi ℓ hlt g x (c, a)).2 ∧
            ∀ (l : Fin D) (w : Fin n) (h : Fin 2),
              (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
              (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, g.j₁, 0) → (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, g.j₂, 0) →
              x.1 (l, w, h) = (setBulkChoi ℓ hlt g x (c, a)).1 (l, w, h) :=
          ⟨rfl, fun l w h e1 e2 e3 e4 =>
            (setBulkChoi_fst_of_ne ℓ hlt g x (c, a) (l, w, h) e1 e2 e3 e4).symm⟩
        rw [if_pos hcond]
        rcases setBulkChoi_eval ℓ hlt g x c a with ⟨hc1, hc2, ha1, ha2⟩
        rw [hc1, hc2, ha1, ha2]
        ring
      · intro z hne
        have hcond : x.2 = z.2 ∧ ∀ (l : Fin D) (w : Fin n) (h : Fin 2),
            (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
            (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, g.j₁, 0) → (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, g.j₂, 0) →
            x.1 (l, w, h) = z.1 (l, w, h) := by
          by_contra hc; rw [if_neg hc, zero_mul] at hne; exact hne rfl
        refine ⟨((z.1 (⟨ℓ.1 + 1, hlt⟩, g.j₁, 0), z.1 (⟨ℓ.1 + 1, hlt⟩, g.j₂, 0)),
          (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1))), ?_⟩
        apply Prod.ext
        · funext t; unfold setBulkChoi; dsimp only
          split_ifs with e1 e2 e3 e4
          · rw [e1]
          · rw [e2]
          · rw [e3]
          · rw [e4]
          · exact hcond.2 t.1 t.2.1 t.2.2 e1 e2 e3 e4
        · exact hcond.1
    rw [hsum16]
    have hstep_inv : ∀ (k : ℕ) (hk : k + 1 ≤ D), ℓ.1 + 1 ≤ k →
        ∀ z : ABNOut n,
          (4⁻¹ : ℂ) *
            g.U (x.1 (⟨ℓ.1 + 1, hlt⟩, g.j₁, 0), x.1 (⟨ℓ.1 + 1, hlt⟩, g.j₂, 0))
                (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
            (∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
              star (g.U c a) *
                abnRawStepHistory W ξ k hk (setBulkChoi ℓ hlt g x (c, a)).1 z) =
          abnRawStepHistory W ξ k hk x.1 z := by
      intro k
      induction k with
      | zero => intro _ hle; omega
      | succ k' ih =>
          intro hk hle z
          by_cases hbase : k' = ℓ.1
          · subst hbase
            have hk_eq : (⟨ℓ.1 + 1, hk⟩ : Fin D) = ⟨ℓ.1 + 1, hlt⟩ := rfl
            have hk'_eq : (⟨ℓ.1, Nat.le_of_succ_le hk⟩ : Fin D) = ℓ := Fin.ext rfl
            have h_top1 : ∀ c a : Fin 2 × Fin 2,
                (fun j => (setBulkChoi ℓ hlt g x (c, a)).1 (⟨ℓ.1 + 1, hk⟩, j, 1)) =
                (fun j => x.1 (⟨ℓ.1 + 1, hlt⟩, j, 1)) := by
              intro c a; funext j; rw [hk_eq]
              exact setBulkChoi_fst_of_ne ℓ hlt g x (c, a) (⟨ℓ.1 + 1, hlt⟩, j, 1)
                (fun h => hll' (Prod.mk.inj h).1.symm)
                (fun h => hll' (Prod.mk.inj h).1.symm)
                (fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))
                (fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))
            have h_prev : ∀ c a : Fin 2 × Fin 2,
                abnRawPrevFactor W ξ (setBulkChoi ℓ hlt g x (c, a)).1 ℓ.1 (Nat.le_of_succ_le hk) =
                abnRawPrevFactor W ξ x.1 ℓ.1 (Nat.le_of_succ_le hk) := by
              intro c a
              refine abnRawPrevFactor_congr_bulk W ξ ℓ.1 (Nat.le_of_succ_le hk) fun l w h hcond => ?_
              exact setBulkChoi_fst_of_ne ℓ hlt g x (c, a) (l, w, h)
                (fun e => by
                  have hl := congrArg (Fin.val ∘ Prod.fst) e
                  have hh := (Prod.mk.inj (Prod.mk.inj e).2).2
                  dsimp at hl
                  rcases hcond with h1 | ⟨_, hh0⟩
                  · omega
                  · rw [hh] at hh0; exact absurd hh0 (by decide))
                (fun e => by
                  have hl := congrArg (Fin.val ∘ Prod.fst) e
                  have hh := (Prod.mk.inj (Prod.mk.inj e).2).2
                  dsimp at hl
                  rcases hcond with h1 | ⟨_, hh0⟩
                  · omega
                  · rw [hh] at hh0; exact absurd hh0 (by decide))
                (fun e => by
                  have hl := congrArg (Fin.val ∘ Prod.fst) e; dsimp at hl
                  rcases hcond with h1 | ⟨h2, _⟩ <;> omega)
                (fun e => by
                  have hl := congrArg (Fin.val ∘ Prod.fst) e; dsimp at hl
                  rcases hcond with h1 | ⟨h2, _⟩ <;> omega)
            have hexp_ca : ∀ c a : Fin 2 × Fin 2,
                abnRawStepHistory W ξ (ℓ.1 + 1) hk (setBulkChoi ℓ hlt g x (c, a)).1 z =
                W ⟨ℓ.1 + 1, hlt⟩ z (fun j => x.1 (⟨ℓ.1 + 1, hlt⟩, j, 1)) *
                  W ℓ (setOnPair g.j₁ g.j₂ (fun j => x.1 (⟨ℓ.1 + 1, hlt⟩, j, 0)) c)
                      (setOnPair g.j₁ g.j₂ (fun j => x.1 (ℓ, j, 1)) a) *
                  abnRawPrevFactor W ξ x.1 ℓ.1 (Nat.le_of_succ_le hk) := by
              intro c a
              conv_lhs => rw [abnRawStepHistory]
              rw [h_top1, hk_eq, setBulkChoi_slice_upper0, abnRawStepHistory_eq_mul_prev,
                hk'_eq, setBulkChoi_slice_lower1, h_prev]
              ring
            simp_rw [hexp_ca]
            rw [sum16_pull_three,
              singleGate_choi_contract g hU hR hWℓ
                (fun j => x.1 (⟨ℓ.1 + 1, hlt⟩, j, 0)) (fun j => x.1 (ℓ, j, 1))]
            conv_rhs => rw [abnRawStepHistory]
            rw [hk_eq, abnRawStepHistory_eq_mul_prev, hk'_eq]
            ring
          · have hle' : ℓ.1 + 1 ≤ k' := by omega
            have h_top1 : ∀ c a : Fin 2 × Fin 2,
                (fun j => (setBulkChoi ℓ hlt g x (c, a)).1 (⟨k' + 1, hk⟩, j, 1)) =
                (fun j => x.1 (⟨k' + 1, hk⟩, j, 1)) := by
              intro c a; funext j
              exact setBulkChoi_fst_of_ne ℓ hlt g x (c, a) (⟨k' + 1, hk⟩, j, 1)
                (fun e => by have := congrArg (Fin.val ∘ Prod.fst) e; dsimp at this; omega)
                (fun e => by have := congrArg (Fin.val ∘ Prod.fst) e; dsimp at this; omega)
                (fun e => by have := congrArg (Fin.val ∘ Prod.fst) e; dsimp at this; omega)
                (fun e => by have := congrArg (Fin.val ∘ Prod.fst) e; dsimp at this; omega)
            have h_top0 : ∀ c a : Fin 2 × Fin 2,
                (fun j => (setBulkChoi ℓ hlt g x (c, a)).1 (⟨k' + 1, hk⟩, j, 0)) =
                (fun j => x.1 (⟨k' + 1, hk⟩, j, 0)) := by
              intro c a; funext j
              exact setBulkChoi_fst_of_ne ℓ hlt g x (c, a) (⟨k' + 1, hk⟩, j, 0)
                (fun e => by have := congrArg (Fin.val ∘ Prod.fst) e; dsimp at this; omega)
                (fun e => by have := congrArg (Fin.val ∘ Prod.fst) e; dsimp at this; omega)
                (fun e => by have := congrArg (Fin.val ∘ Prod.fst) e; dsimp at this; omega)
                (fun e => by have := congrArg (Fin.val ∘ Prod.fst) e; dsimp at this; omega)
            have hstep_ca : ∀ c a : Fin 2 × Fin 2,
                abnRawStepHistory W ξ (k' + 1) hk (setBulkChoi ℓ hlt g x (c, a)).1 z =
                W ⟨k' + 1, hk⟩ z (fun j => x.1 (⟨k' + 1, hk⟩, j, 1)) *
                  abnRawStepHistory W ξ k' (Nat.le_of_succ_le hk)
                    (setBulkChoi ℓ hlt g x (c, a)).1 (fun j => x.1 (⟨k' + 1, hk⟩, j, 0)) := by
              intro c a; conv_lhs => rw [abnRawStepHistory]; rw [h_top1, h_top0]
            simp_rw [hstep_ca]
            rw [sum16_pull_two, ih (Nat.le_of_succ_le hk) hle']
            rfl
    exact hstep_inv (D - 1) (Nat.sub_add_cancel hD).le (by omega) x.2
  · rw [(abnCheck_ker_iff_lambdaUniv hD hδ _).2.2 ℓ hlt g hU,
      abnLambdaUniv_mulVec_abnCustomPEPSVec hD W δ ξ, Matrix.mulVec_smul]
    suffices h0 : (1 - abnFinalChoiProj ℓ g) *ᵥ abnRawHistoryVec W hD ξ = 0 by
      rw [h0, smul_zero]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    symm
    funext x
    rcases D with _ | D'
    · cases hD
    have hℓ_eq : ℓ = ⟨D', Nat.lt_succ_self D'⟩ := Fin.ext (by dsimp; have := ℓ.2; omega)
    subst hℓ_eq
    let ℓlast : Fin (D' + 1) := ⟨D', Nat.lt_succ_self D'⟩
    let setFinal16 : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ABNSystem n (D' + 1) := fun ca =>
      (fun t =>
        if t = (ℓlast, g.j₁, 1) then ca.2.1
        else if t = (ℓlast, g.j₂, 1) then ca.2.2
        else x.1 t,
       setOnPair g.j₁ g.j₂ x.2 ca.1)
    have hsum16 : (abnFinalChoiProj ℓlast g *ᵥ abnRawHistoryVec W hD ξ) x =
        (4⁻¹ : ℂ) *
          g.U (x.2 g.j₁, x.2 g.j₂) (x.1 (ℓlast, g.j₁, 1), x.1 (ℓlast, g.j₂, 1)) *
          ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
            star (g.U c a) * abnRawHistoryVec W hD ξ (setFinal16 (c, a)) := by
      simp only [Matrix.mulVec, dotProduct, abnFinalChoiProj, Matrix.of_apply]
      rw [sum_univ_of_injective_support (g := setFinal16)]
      · rw [Fintype.sum_prod_type, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
        have hcond : (∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → x.2 w = (setFinal16 (c, a)).2 w) ∧
            ∀ (l : Fin (D' + 1)) (w : Fin n) (h : Fin 2),
              (l, w, h) ≠ (ℓlast, g.j₁, 1) → (l, w, h) ≠ (ℓlast, g.j₂, 1) →
              x.1 (l, w, h) = (setFinal16 (c, a)).1 (l, w, h) := by
          refine ⟨fun w e1 e2 => ?_, fun l w h e1 e2 => ?_⟩
          · dsimp [setFinal16, setOnPair]; simp [e1, e2]
          · dsimp [setFinal16]; simp [e1, e2]
        rw [if_pos hcond]
        have hn12 : (ℓlast, g.j₂, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
          fun h => g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
        have hc1 : (setFinal16 (c, a)).2 g.j₁ = c.1 := by simp [setFinal16, setOnPair]
        have hc2 : (setFinal16 (c, a)).2 g.j₂ = c.2 := by simp [setFinal16, setOnPair, g.hne.symm]
        have ha1 : (setFinal16 (c, a)).1 (ℓlast, g.j₁, 1) = a.1 := by simp [setFinal16]
        have ha2 : (setFinal16 (c, a)).1 (ℓlast, g.j₂, 1) = a.2 := by simp [setFinal16, hn12]
        rw [hc1, hc2, ha1, ha2]; ring
      · rintro ⟨⟨c₁, c₂⟩, ⟨a₁, a₂⟩⟩ ⟨⟨d₁, d₂⟩, ⟨b₁, b₂⟩⟩ heq
        have hc1 := congrFun (congrArg Prod.snd heq) g.j₁
        have hc2 := congrFun (congrArg Prod.snd heq) g.j₂
        have ha1 := congrFun (congrArg Prod.fst heq) (ℓlast, g.j₁, 1)
        have ha2 := congrFun (congrArg Prod.fst heq) (ℓlast, g.j₂, 1)
        have hn12 : (ℓlast, g.j₂, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
          fun h => g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
        simp only [setFinal16, setOnPair, ↓reduceIte, g.hne.symm, hn12] at hc1 hc2 ha1 ha2
        exact Prod.ext (Prod.ext hc1 hc2) (Prod.ext ha1 ha2)
      · intro z hne
        have hcond : (∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → x.2 w = z.2 w) ∧
            ∀ (l : Fin (D' + 1)) (w : Fin n) (h : Fin 2),
              (l, w, h) ≠ (ℓlast, g.j₁, 1) → (l, w, h) ≠ (ℓlast, g.j₂, 1) →
              x.1 (l, w, h) = z.1 (l, w, h) := by
          by_contra hc; rw [if_neg hc, zero_mul] at hne; exact hne rfl
        refine ⟨((z.2 g.j₁, z.2 g.j₂), (z.1 (ℓlast, g.j₁, 1), z.1 (ℓlast, g.j₂, 1))), ?_⟩
        apply Prod.ext
        · funext t; dsimp [setFinal16]
          split_ifs with e1 e2
          · rw [e1]
          · rw [e2]
          · exact hcond.2 t.1 t.2.1 t.2.2 e1 e2
        · funext w; dsimp [setFinal16, setOnPair]
          split_ifs with e1 e2
          · rw [e1]
          · rw [e2]
          · exact hcond.1 w e1 e2
    rw [hsum16]
    unfold abnRawHistoryVec
    have h_l1 : ∀ c a : Fin 2 × Fin 2,
        (fun j => (setFinal16 (c, a)).1 (ℓlast, j, 1)) =
        setOnPair g.j₁ g.j₂ (fun j => x.1 (ℓlast, j, 1)) a := by
      intro c a; funext j
      dsimp [setFinal16, setOnPair]
      by_cases hj1 : j = g.j₁
      · subst hj1; simp
      · by_cases hj2 : j = g.j₂
        · subst hj2
          have hn12 : (ℓlast, g.j₂, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
            fun h => g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
          simp [hj1, hn12]
        · have hne1 : (ℓlast, j, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
            fun h => hj1 (Prod.mk.inj (Prod.mk.inj h).2).1
          have hne2 : (ℓlast, j, (1 : Fin 2)) ≠ (ℓlast, g.j₂, 1) :=
            fun h => hj2 (Prod.mk.inj (Prod.mk.inj h).2).1
          simp [hj1, hj2, hne1, hne2]
    have h_prev : ∀ c a : Fin 2 × Fin 2,
        abnRawPrevFactor W ξ (setFinal16 (c, a)).1 D' (le_refl (D' + 1)) =
        abnRawPrevFactor W ξ x.1 D' (le_refl (D' + 1)) := by
      intro c a
      refine abnRawPrevFactor_congr_bulk W ξ D' (le_refl (D' + 1)) fun l w h hcond => ?_
      dsimp [setFinal16]
      have hn1 : (l, w, h) ≠ (ℓlast, g.j₁, 1) := by
        intro e
        have hl := congrArg (Fin.val ∘ Prod.fst) e
        have hh := (Prod.mk.inj (Prod.mk.inj e).2).2
        dsimp [ℓlast] at hl
        rcases hcond with h1 | ⟨_, hh0⟩
        · omega
        · rw [hh] at hh0; exact absurd hh0 (by decide)
      have hn2 : (l, w, h) ≠ (ℓlast, g.j₂, 1) := by
        intro e
        have hl := congrArg (Fin.val ∘ Prod.fst) e
        have hh := (Prod.mk.inj (Prod.mk.inj e).2).2
        dsimp [ℓlast] at hl
        rcases hcond with h1 | ⟨_, hh0⟩
        · omega
        · rw [hh] at hh0; exact absurd hh0 (by decide)
      simp [hn1, hn2]
    have hpt : ∀ c a : Fin 2 × Fin 2,
        abnRawStepHistory W ξ (D' + 1 - 1) (Nat.sub_add_cancel hD).le
          (setFinal16 (c, a)).1 (setFinal16 (c, a)).2 =
        1 * W ℓlast (setOnPair g.j₁ g.j₂ x.2 c)
            (setOnPair g.j₁ g.j₂ (fun j => x.1 (ℓlast, j, 1)) a) *
          abnRawPrevFactor W ξ x.1 D' (le_refl (D' + 1)) := by
      intro c a
      rw [one_mul]
      change abnRawStepHistory W ξ D' (le_refl (D' + 1))
        (setFinal16 (c, a)).1 (setOnPair g.j₁ g.j₂ x.2 c) = _
      rw [abnRawStepHistory_eq_mul_prev, h_prev]
      have hfin_eq : (⟨D', le_refl (D' + 1)⟩ : Fin (D' + 1)) = ℓlast := rfl
      rw [hfin_eq, h_l1]
    simp_rw [hpt]
    rw [sum16_pull_three, one_mul,
      singleGate_choi_contract g hU hR hWℓ x.2 (fun j => x.1 (ℓlast, j, 1))]
    change _ = abnRawStepHistory W ξ D' (le_refl (D' + 1)) x.1 x.2
    rw [abnRawStepHistory_eq_mul_prev]

/-- Exact frustration-free zero energy `expVal (abnHParent hD a layers δ) (abnPEPSVec layers δ ξ) = 0`
whenever `0 < δ`, every layer is `IsWirePartitionLayer`, and `ABNInitValid a ξ`. -/
theorem expVal_abnHParent_abnPEPSVec_eq_zero {n D : ℕ} (hD : 0 < D) (a : ℕ)
    {layers : Fin D → List (ABNTwoQubitGate n)}
    (hpart : ∀ ℓ : Fin D, IsWirePartitionLayer (layers ℓ))
    {δ : ℝ} (hδ : 0 < δ) {ξ : ABNOut n → ℂ} (hξ : ABNInitValid a ξ) :
    expVal (abnHParent hD a layers δ) (abnPEPSVec layers δ ξ) = 0 := by
  suffices hmul : abnHParent hD a layers δ *ᵥ abnPEPSVec layers δ ξ = 0 by
    unfold expVal; rw [hmul, dotProduct_zero, Complex.zero_re]
  unfold abnHParent abnHIn abnPEPSVec
  rw [Matrix.add_mulVec]
  have hin : (∑ j : Fin n,
      if j.1 < a then
        let P1 : ABNMat n D := Matrix.diagonal fun x => if x.1 (⟨0, hD⟩, j, 0) = 1 then 1 else 0
        abnLambda ⟨0, hD⟩ j δ * P1 * abnLambda ⟨0, hD⟩ j δ
      else 0) *ᵥ abnCustomPEPSVec (fun ℓ => abnLayerUnitary (layers ℓ)) δ ξ = 0 := by
    have hsum_mv : ∀ (S : Finset (Fin n)) (f : Fin n → ABNMat n D) (v : ABNVec n D),
        (∑ j ∈ S, f j) *ᵥ v = ∑ j ∈ S, f j *ᵥ v := by
      intro S f v
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih => rw [Finset.sum_insert hj, Matrix.add_mulVec, ih, Finset.sum_insert hj]
    rw [hsum_mv]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · exact abnSingleInTerm_mulVec_abnCustomPEPSVec_eq_zero hD _ hδ hξ hj
    · exact Matrix.zero_mulVec _
  have hprop : (∑ ℓ : Fin D, ((layers ℓ).map fun g => abnGatePropTerm ℓ g δ).sum) *ᵥ
      abnCustomPEPSVec (fun ℓ => abnLayerUnitary (layers ℓ)) δ ξ = 0 := by
    have hsum_mv : ∀ (S : Finset (Fin D)) (f : Fin D → ABNMat n D) (v : ABNVec n D),
        (∑ ℓ ∈ S, f ℓ) *ᵥ v = ∑ ℓ ∈ S, f ℓ *ᵥ v := by
      intro S f v
      induction S using Finset.induction_on with
      | empty => simp
      | @insert ℓ s hℓ ih => rw [Finset.sum_insert hℓ, Matrix.add_mulVec, ih, Finset.sum_insert hℓ]
    have hlist_mv : ∀ (L : List (ABNMat n D)) (v : ABNVec n D),
        (∀ M ∈ L, M *ᵥ v = 0) → L.sum *ᵥ v = 0 := by
      intro L v
      induction L with
      | nil => intro _; simp
      | cons M Ms ih =>
          intro hL
          rw [List.sum_cons, Matrix.add_mulVec, hL M List.mem_cons_self,
            ih (fun N hN => hL N (List.mem_cons_of_mem M hN)), add_zero]
    rw [hsum_mv]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    refine hlist_mv _ _ fun M hM => ?_
    rcases List.mem_map.mp hM with ⟨g, hg, rfl⟩
    obtain ⟨R, hR, hfac⟩ := isWirePartitionLayer_prod_factor (hpart ℓ) hg
    have hmat : abnLayerUnitary (layers ℓ) = R * abnGateUnitary g := by
      ext x z
      rw [abnLayerUnitary, hfac x z,
        (actsOutsidePair_mul_abnGateUnitary_entry g hR x z).2, mul_comm]
    exact abnGatePropTerm_mulVec_abnCustomPEPSVec_eq_zero hD _ hδ ξ ℓ g
      ((hpart ℓ).1 g hg) hR hmat
  rw [hin, hprop, add_zero]

/-! ### Converse Injective-PEPS Kernel Reconstruction (`expVal (abnHParent ...) Φ = 0 ⟹ Φ = abnPEPSVec ...`) -/

/-- Single-gate `4`-qubit Choi averaging functional on `(ABNOut n → ABNOut n → ℂ)`. -/
private def projGateChoi {n : ℕ} (g : ABNTwoQubitGate n)
    (F : ABNOut n → ABNOut n → ℂ) (u v : ABNOut n) : ℂ :=
  (4⁻¹ : ℂ) * g.U (u g.j₁, u g.j₂) (v g.j₁, v g.j₂) *
    ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
      star (g.U c a) * F (setOnPair g.j₁ g.j₂ u c) (setOnPair g.j₁ g.j₂ v a)

private theorem setOnPair_comm_of_disjoint {n : ℕ} {j₁ j₂ k₁ k₂ : Fin n}
    (h11 : j₁ ≠ k₁) (h12 : j₁ ≠ k₂) (h21 : j₂ ≠ k₁) (h22 : j₂ ≠ k₂)
    (x : ABNOut n) (ab cd : Fin 2 × Fin 2) :
    setOnPair j₁ j₂ (setOnPair k₁ k₂ x cd) ab =
      setOnPair k₁ k₂ (setOnPair j₁ j₂ x ab) cd := by
  funext w
  unfold setOnPair
  by_cases hw1 : w = j₁
  · subst hw1; simp [h11, h12]
  · by_cases hw2 : w = j₂
    · subst hw2; simp [hw1, h21, h22]
    · by_cases hk1 : w = k₁
      · subst hk1; simp [hw1, hw2]
      · by_cases hk2 : w = k₂
        · subst hk2; simp [hw1, hw2, hk1]
        · simp [hw1, hw2, hk1, hk2]

private theorem coveredWires_nil {n : ℕ} :
    coveredWires ([] : List (ABNTwoQubitGate n)) = [] := rfl

private theorem coveredWires_cons {n : ℕ} (g : ABNTwoQubitGate n) (Gs : List (ABNTwoQubitGate n)) :
    coveredWires (g :: Gs) = g.j₁ :: g.j₂ :: coveredWires Gs := rfl

private theorem mem_coveredWires_left {n : ℕ} {g : ABNTwoQubitGate n}
    {G : List (ABNTwoQubitGate n)} (hg : g ∈ G) : g.j₁ ∈ coveredWires G := by
  induction G with
  | nil => cases hg
  | cons g₀ Gs ih =>
      rw [coveredWires_cons]
      rcases List.mem_cons.mp hg with rfl | hms
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hms))

private theorem mem_coveredWires_right {n : ℕ} {g : ABNTwoQubitGate n}
    {G : List (ABNTwoQubitGate n)} (hg : g ∈ G) : g.j₂ ∈ coveredWires G := by
  induction G with
  | nil => cases hg
  | cons g₀ Gs ih =>
      rw [coveredWires_cons]
      rcases List.mem_cons.mp hg with rfl | hms
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hms))

/-- Explicit matrix entry of a disjoint-wire gate list product `(G.map abnGateUnitary).prod`. -/
private theorem prod_abnGateUnitary_apply_of_nodup {n : ℕ} :
    ∀ (G : List (ABNTwoQubitGate n)),
      (coveredWires G).Nodup →
      ∀ u v : ABNOut n,
        (G.map abnGateUnitary).prod u v =
          if ∀ w : Fin n, w ∉ coveredWires G → u w = v w then
            (G.map fun g => g.U (u g.j₁, u g.j₂) (v g.j₁, v g.j₂)).prod
          else 0
  | [], _, u, v => by
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply, coveredWires_nil]
      by_cases h : u = v
      · subst h; simp
      · rw [if_neg h]
        have hn : ¬ (∀ w : Fin n, w ∉ ([] : List (Fin n)) → u w = v w) := fun hc =>
          h (funext fun w => hc w (List.not_mem_nil))
        rw [if_neg hn]
  | g :: Gs, hnd, u, v => by
      rw [coveredWires_cons, List.nodup_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hj1_not, hj2_not, hnd_Gs⟩
      have hj1_Gs : g.j₁ ∉ coveredWires Gs := fun hm => hj1_not (List.mem_cons_of_mem _ hm)
      have hj2_Gs : g.j₂ ∉ coveredWires Gs := hj2_not
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      by_cases hout : ∀ w : Fin n, w ∉ coveredWires (g :: Gs) → u w = v w
      · rw [if_pos hout]
        let z₀ : ABNOut n := setOnPair g.j₁ g.j₂ u (v g.j₁, v g.j₂)
        rw [Finset.sum_eq_single z₀]
        · have hg_entry : abnGateUnitary g u z₀ = g.U (u g.j₁, u g.j₂) (v g.j₁, v g.j₂) := by
            unfold abnGateUnitary; rw [Matrix.of_apply]
            have hcond : ∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → u w = z₀ w := by
              intro w h1 h2; simp [z₀, setOnPair, h1, h2]
            rw [if_pos hcond]
            simp [z₀, setOnPair, g.hne.symm]
          rw [hg_entry, prod_abnGateUnitary_apply_of_nodup Gs hnd_Gs z₀ v]
          have hGs_out : ∀ w : Fin n, w ∉ coveredWires Gs → z₀ w = v w := by
            intro w hw
            by_cases h1 : w = g.j₁
            · subst h1; simp [z₀, setOnPair]
            · by_cases h2 : w = g.j₂
              · subst h2; simp [z₀, setOnPair, g.hne.symm]
              · have hnot : w ∉ coveredWires (g :: Gs) := by
                  rw [coveredWires_cons]; simp [h1, h2, hw]
                dsimp [z₀, setOnPair]; simp [h1, h2, hout w hnot]
          rw [if_pos hGs_out]
          congr 1; congr 1
          refine List.map_congr_left fun g' hg' => ?_
          have h11 : g'.j₁ ≠ g.j₁ := fun e => hj1_Gs (e ▸ mem_coveredWires_left hg')
          have h12 : g'.j₁ ≠ g.j₂ := fun e => hj2_Gs (e ▸ mem_coveredWires_left hg')
          have h21 : g'.j₂ ≠ g.j₁ := fun e => hj1_Gs (e ▸ mem_coveredWires_right hg')
          have h22 : g'.j₂ ≠ g.j₂ := fun e => hj2_Gs (e ▸ mem_coveredWires_right hg')
          simp [z₀, setOnPair, h11, h12, h21, h22]
        · intro z _ hzne
          by_cases hg_cond : ∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → u w = z w
          · rw [prod_abnGateUnitary_apply_of_nodup Gs hnd_Gs z v]
            have hnGs : ¬ (∀ w : Fin n, w ∉ coveredWires Gs → z w = v w) := by
              intro hc
              apply hzne
              funext w
              dsimp [z₀, setOnPair]
              by_cases h1 : w = g.j₁
              · subst h1; simp only [↓reduceIte]; exact hc g.j₁ hj1_Gs
              · by_cases h2 : w = g.j₂
                · subst h2; simp [h1]; exact hc g.j₂ hj2_Gs
                · simp [h1, h2]; exact (hg_cond w h1 h2).symm
            rw [if_neg hnGs, mul_zero]
          · unfold abnGateUnitary; rw [Matrix.of_apply, if_neg hg_cond, zero_mul]
        · intro h; exact absurd (Finset.mem_univ z₀) h
      · rw [if_neg hout]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hg_cond : ∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → u w = z w
        · rw [prod_abnGateUnitary_apply_of_nodup Gs hnd_Gs z v]
          have hnGs : ¬ (∀ w : Fin n, w ∉ coveredWires Gs → z w = v w) := by
            intro hc
            apply hout
            intro w hw
            rw [coveredWires_cons] at hw
            simp only [List.mem_cons, not_or] at hw
            exact (hg_cond w hw.1 hw.2.1).trans (hc w hw.2.2)
          rw [if_neg hnGs, mul_zero]
        · unfold abnGateUnitary; rw [Matrix.of_apply, if_neg hg_cond, zero_mul]

private theorem coveredWires_of_isWirePartitionLayer {n : ℕ} {L : List (ABNTwoQubitGate n)}
    (hL : IsWirePartitionLayer L) :
    (coveredWires L).Nodup ∧ ∀ w : Fin n, w ∈ coveredWires L := by
  have hcount : ∀ (G : List (ABNTwoQubitGate n)) (w : Fin n),
      (∀ g ∈ G, g.j₁ ≠ g.j₂) →
      (coveredWires G).count w = (G.filter fun g => w = g.j₁ ∨ w = g.j₂).length := by
    intro G w
    induction G with
    | nil => intro _; simp [coveredWires_nil]
    | cons g Gs ih =>
        intro hne
        have hgne := hne g List.mem_cons_self
        have ih' := ih fun g' hg' => hne g' (List.mem_cons_of_mem g hg')
        rw [coveredWires_cons, List.count_cons, List.count_cons, List.filter_cons, ih']
        by_cases h1 : w = g.j₁
        · subst h1
          have h2 : g.j₁ ≠ g.j₂ := hgne
          simp [h2, h2.symm]
        · by_cases h2 : w = g.j₂
          · subst h2
            simp [h1]
            omega
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have hcnt1 : ∀ w : Fin n, (coveredWires L).count w = 1 := fun w => by
    rw [hcount L w (fun g _ => g.hne), hL.2 w]
  refine ⟨List.nodup_iff_count_le_one.mpr fun w => (hcnt1 w).le,
    fun w => List.count_pos_iff.mp (by rw [hcnt1 w]; decide)⟩

/-- Iterated Choi-averaging functional over a gate list `G`. -/
private def avgGateListChoi {n : ℕ} :
    List (ABNTwoQubitGate n) → (ABNOut n → ABNOut n → ℂ) → (ABNOut n → ABNOut n → ℂ)
  | [], F => F
  | g :: Gs, F =>
      avgGateListChoi Gs (fun u v =>
        (4⁻¹ : ℂ) * ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
          star (g.U c a) * F (setOnPair g.j₁ g.j₂ u c) (setOnPair g.j₁ g.j₂ v a))

private theorem avgGateListChoi_indep {n : ℕ} :
    ∀ (G : List (ABNTwoQubitGate n)) (T : Finset (Fin n))
      (F : ABNOut n → ABNOut n → ℂ),
      (∀ u₁ u₂ v₁ v₂ : ABNOut n,
        (∀ w : Fin n, w ∉ T → u₁ w = u₂ w ∧ v₁ w = v₂ w) → F u₁ v₁ = F u₂ v₂) →
      ∀ u₁ u₂ v₁ v₂ : ABNOut n,
        (∀ w : Fin n, w ∉ T ∪ (coveredWires G).toFinset → u₁ w = u₂ w ∧ v₁ w = v₂ w) →
        avgGateListChoi G F u₁ v₁ = avgGateListChoi G F u₂ v₂
  | [], T, F, hF, u₁, u₂, v₁, v₂, hw => by
      dsimp [avgGateListChoi]
      refine hF u₁ u₂ v₁ v₂ fun w hwT => hw w ?_
      rw [coveredWires_nil]; simp [hwT]
  | g :: Gs, T, F, hF, u₁, u₂, v₁, v₂, hw => by
      dsimp [avgGateListChoi]
      let T' : Finset (Fin n) := insert g.j₁ (insert g.j₂ T)
      have hHg : ∀ x₁ x₂ y₁ y₂ : ABNOut n,
          (∀ w : Fin n, w ∉ T' → x₁ w = x₂ w ∧ y₁ w = y₂ w) →
          ((4⁻¹ : ℂ) * ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
            star (g.U c a) * F (setOnPair g.j₁ g.j₂ x₁ c) (setOnPair g.j₁ g.j₂ y₁ a)) =
          ((4⁻¹ : ℂ) * ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
            star (g.U c a) * F (setOnPair g.j₁ g.j₂ x₂ c) (setOnPair g.j₁ g.j₂ y₂ a)) := by
        intro x₁ x₂ y₁ y₂ hxy
        congr 1
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
        congr 1
        refine hF _ _ _ _ fun w hwT => ?_
        unfold setOnPair
        by_cases h1 : w = g.j₁; · subst h1; simp
        by_cases h2 : w = g.j₂; · subst h2; simp [h1]
        have hnT' : w ∉ T' := by simp [T', h1, h2, hwT]
        simp [h1, h2, (hxy w hnT').1, (hxy w hnT').2]
      refine avgGateListChoi_indep Gs T' _ hHg u₁ u₂ v₁ v₂ fun w hw' => hw w ?_
      intro hmem
      apply hw'
      rw [coveredWires_cons] at hmem
      simp only [T', List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hmem ⊢
      tauto

/-- **Single-Layer Rank-1 Factorization Lemma:**
If `IsWirePartitionLayer L` and `F : ABNOut n → ABNOut n → ℂ` satisfies `projGateChoi g F = F` for
every `g ∈ L`, then `∀ u v, F u v = abnLayerUnitary L u v * avgGateListChoi L F 0 0`. -/
private theorem factor_of_all_projGateChoi {n : ℕ} {L : List (ABNTwoQubitGate n)}
    (hL : IsWirePartitionLayer L) {F : ABNOut n → ABNOut n → ℂ}
    (hF : ∀ g ∈ L, ∀ u v : ABNOut n, projGateChoi g F u v = F u v) :
    ∀ u v : ABNOut n, F u v = abnLayerUnitary L u v * avgGateListChoi L F 0 0 := by
  rcases coveredWires_of_isWirePartitionLayer hL with ⟨hnd_L, hcov_L⟩
  have hsub : ∀ (G : List (ABNTwoQubitGate n)),
      (coveredWires G).Nodup →
      ∀ (F' : ABNOut n → ABNOut n → ℂ),
      (∀ g ∈ G, ∀ u v, projGateChoi g F' u v = F' u v) →
      ∀ u v : ABNOut n,
        F' u v =
          (G.map fun g => g.U (u g.j₁, u g.j₂) (v g.j₁, v g.j₂)).prod *
            avgGateListChoi G F' u v := by
    intro G
    induction G with
    | nil =>
        intro _ F' _ u v
        simp [avgGateListChoi]
    | cons g Gs ih =>
        intro hnd F' hGF' u v
        rw [coveredWires_cons, List.nodup_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨hj1_not, hj2_not, hnd_Gs⟩
        have hj1_Gs : g.j₁ ∉ coveredWires Gs := fun hm => hj1_not (List.mem_cons_of_mem _ hm)
        have hj2_Gs : g.j₂ ∉ coveredWires Gs := hj2_not
        let H_g : ABNOut n → ABNOut n → ℂ := fun x y =>
          (4⁻¹ : ℂ) * ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
            star (g.U c a) * F' (setOnPair g.j₁ g.j₂ x c) (setOnPair g.j₁ g.j₂ y a)
        have hF'_eq : F' u v = g.U (u g.j₁, u g.j₂) (v g.j₁, v g.j₂) * H_g u v := by
          rw [← hGF' g List.mem_cons_self u v]
          unfold projGateChoi H_g
          ring
        have hHg_choi : ∀ g' ∈ Gs, ∀ x y, projGateChoi g' H_g x y = H_g x y := by
          intro g' hg' x y
          have h11 : g'.j₁ ≠ g.j₁ := fun e => hj1_Gs (e ▸ mem_coveredWires_left hg')
          have h12 : g'.j₁ ≠ g.j₂ := fun e => hj2_Gs (e ▸ mem_coveredWires_left hg')
          have h21 : g'.j₂ ≠ g.j₁ := fun e => hj1_Gs (e ▸ mem_coveredWires_right hg')
          have h22 : g'.j₂ ≠ g.j₂ := fun e => hj2_Gs (e ▸ mem_coveredWires_right hg')
          have hset_u : ∀ c : Fin 2 × Fin 2,
              ((setOnPair g.j₁ g.j₂ x c) g'.j₁, (setOnPair g.j₁ g.j₂ x c) g'.j₂) =
              (x g'.j₁, x g'.j₂) := fun c => by simp [setOnPair, h11, h12, h21, h22]
          have hset_v : ∀ a : Fin 2 × Fin 2,
              ((setOnPair g.j₁ g.j₂ y a) g'.j₁, (setOnPair g.j₁ g.j₂ y a) g'.j₂) =
              (y g'.j₁, y g'.j₂) := fun a => by simp [setOnPair, h11, h12, h21, h22]
          have hrhs :
              H_g x y =
              (4⁻¹ : ℂ) * ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
                star (g.U c a) * projGateChoi g' F' (setOnPair g.j₁ g.j₂ x c) (setOnPair g.j₁ g.j₂ y a) := by
            dsimp only [H_g]
            congr 1
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
            rw [hGF' g' (List.mem_cons_of_mem g hg')]
          conv_rhs => rw [hrhs]
          unfold projGateChoi
          dsimp only [H_g]
          simp_rw [hset_u, hset_v]
          have hswap4 : ∀ (K : Fin 2 × Fin 2 → Fin 2 × Fin 2 → Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ),
              (∑ c', ∑ a', ∑ c, ∑ a, K c' a' c a) = ∑ c, ∑ a, ∑ c', ∑ a', K c' a' c a := by
            intro K
            calc (∑ c', ∑ a', ∑ c, ∑ a, K c' a' c a)
                = ∑ c', ∑ c, ∑ a', ∑ a, K c' a' c a :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ c, ∑ c', ∑ a, ∑ a', K c' a' c a := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ c, ∑ a, ∑ c', ∑ a', K c' a' c a :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          simp_rw [Finset.mul_sum]
          rw [hswap4]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun a' _ => ?_
          rw [setOnPair_comm_of_disjoint h11.symm h21.symm h12.symm h22.symm,
              setOnPair_comm_of_disjoint h11.symm h21.symm h12.symm h22.symm]
          ring
        rw [hF'_eq, ih hnd_Gs H_g hHg_choi u v]
        simp only [List.map_cons, List.prod_cons, avgGateListChoi]
        dsimp only [H_g]
        ring
  intro u v
  rw [hsub L hnd_L F hF u v]
  have hunit : abnLayerUnitary L u v =
      (L.map fun g => g.U (u g.j₁, u g.j₂) (v g.j₁, v g.j₂)).prod := by
    unfold abnLayerUnitary
    rw [prod_abnGateUnitary_apply_of_nodup L hnd_L u v,
      if_pos (fun w hw => absurd (hcov_L w) hw)]
  have hconst : avgGateListChoi L F u v = avgGateListChoi L F 0 0 := by
    refine avgGateListChoi_indep L ∅ F
      (fun u₁ u₂ v₁ v₂ h => by
        have hu : u₁ = u₂ := funext fun w => (h w (Finset.notMem_empty w)).1
        have hv : v₁ = v₂ := funext fun w => (h w (Finset.notMem_empty w)).2
        rw [hu, hv])
      u 0 v 0 fun w hw => ?_
    exfalso
    apply hw
    rw [Finset.empty_union, List.mem_toFinset]
    exact hcov_L w
  rw [hunit, hconst]

/-- Every column of a unitary matrix on `ABNOut n` has at least one nonzero entry. -/
private theorem exists_ne_zero_entry_of_unitary {n : ℕ}
    {M : Matrix (ABNOut n) (ABNOut n) ℂ} (hM : M ∈ Matrix.unitaryGroup (ABNOut n) ℂ)
    (v : ABNOut n) :
    ∃ u : ABNOut n, M u v ≠ 0 := by
  by_contra hall
  push Not at hall
  have hu : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  have h1 := congrFun (congrFun hu v) v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, hall, mul_zero,
    Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- Suffix product of raw history weights across layers `k + 1 .. D - 1`:
at `k = D - 1` equals `1`, and at `k < D - 1` multiplies `W_{D-1}(y, b_{D-1,1}) ··· W_{k+1}(b_{k+2,0}, b_{k+1,1})`. -/
private def abnRawSuffixProd {n D : ℕ} (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (b : ABNBulk n D) (y : ABNOut n) :
    ℕ → ℂ
  | k =>
      if hk : k + 1 < D then
        abnRawSuffixProd W b y (k + 1) *
          (if hk2 : k + 2 < D then
            W ⟨k + 1, hk⟩ (fun j => b (⟨k + 2, hk2⟩, j, 0)) (fun j => b (⟨k + 1, hk⟩, j, 1))
           else
            W ⟨k + 1, hk⟩ y (fun j => b (⟨k + 1, hk⟩, j, 1)))
      else 1
termination_by k => D - k

private theorem abnRawSuffixProd_of_not_lt {n D : ℕ}
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (b : ABNBulk n D) (y : ABNOut n) {k : ℕ} (hnlt : ¬ (k + 1 < D)) :
    abnRawSuffixProd W b y k = 1 := by
  rw [abnRawSuffixProd]; simp [hnlt]

private theorem abnRawSuffixProd_of_lt {n D : ℕ}
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (b : ABNBulk n D) (y : ABNOut n) {k : ℕ} (hlt : k + 1 < D) :
    abnRawSuffixProd W b y k =
      abnRawSuffixProd W b y (k + 1) *
        (if hk2 : k + 2 < D then
          W ⟨k + 1, hlt⟩ (fun j => b (⟨k + 2, hk2⟩, j, 0)) (fun j => b (⟨k + 1, hlt⟩, j, 1))
         else
          W ⟨k + 1, hlt⟩ y (fun j => b (⟨k + 1, hlt⟩, j, 1))) := by
  rw [abnRawSuffixProd]; simp [hlt]

private theorem abnRawSuffixProd_congr {n D : ℕ}
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ) :
    ∀ (k : ℕ) {b₁ b₂ : ABNBulk n D} {y₁ y₂ : ABNOut n},
      y₁ = y₂ →
      (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
        k + 1 < l.1 ∨ (l.1 = k + 1 ∧ h = 1) → b₁ (l, w, h) = b₂ (l, w, h)) →
      abnRawSuffixProd W b₁ y₁ k = abnRawSuffixProd W b₂ y₂ k := by
  intro k
  induction h : D - k generalizing k with
  | zero =>
      intro b₁ b₂ y₁ y₂ _ _
      have hnlt : ¬ (k + 1 < D) := by omega
      rw [abnRawSuffixProd_of_not_lt W b₁ y₁ hnlt, abnRawSuffixProd_of_not_lt W b₂ y₂ hnlt]
  | succ d ih =>
      intro b₁ b₂ y₁ y₂ hy hb
      by_cases hlt : k + 1 < D
      · rw [abnRawSuffixProd_of_lt W b₁ y₁ hlt, abnRawSuffixProd_of_lt W b₂ y₂ hlt]
        have htail := ih (k + 1) (by omega) hy fun l w h' hcond =>
          hb l w h' (by rcases hcond with h1 | ⟨h2, _⟩ <;> [left; left] <;> omega)
        rw [htail]
        congr 1
        have h1 : (fun j => b₁ (⟨k + 1, hlt⟩, j, 1)) = (fun j => b₂ (⟨k + 1, hlt⟩, j, 1)) :=
          funext fun j => hb ⟨k + 1, hlt⟩ j 1 (Or.inr ⟨rfl, rfl⟩)
        split_ifs with hk2
        · have h0 : (fun j => b₁ (⟨k + 2, hk2⟩, j, 0)) = (fun j => b₂ (⟨k + 2, hk2⟩, j, 0)) :=
            funext fun j => hb ⟨k + 2, hk2⟩ j 0 (Or.inl (by dsimp; omega))
          rw [h0, h1]
        · rw [hy, h1]
      · rw [abnRawSuffixProd_of_not_lt W b₁ y₁ hlt, abnRawSuffixProd_of_not_lt W b₂ y₂ hlt]

/-- For unitary layer matrices `W`, for every `k` and every prefix bulk `b₀`, there exist `b` and `y`
agreeing with `b₀` on all coordinates `l.1 < k + 1` and `(k + 1, ·, 0)` such that
`abnRawSuffixProd W b y k ≠ 0`. -/
private theorem exists_abnRawSuffixProd_ne_zero {n D : ℕ}
    {W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ}
    (hW : ∀ ℓ : Fin D, W ℓ ∈ Matrix.unitaryGroup (ABNOut n) ℂ) :
    ∀ (k : ℕ) (b₀ : ABNBulk n D),
      ∃ (b : ABNBulk n D) (y : ABNOut n),
        (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
          l.1 ≤ k ∨ (l.1 = k + 1 ∧ h = 0) → b (l, w, h) = b₀ (l, w, h)) ∧
        abnRawSuffixProd W b y k ≠ 0 := by
  intro k
  induction h : D - k generalizing k with
  | zero =>
      intro b₀
      have hnlt : ¬ (k + 1 < D) := by omega
      refine ⟨b₀, 0, fun _ _ _ _ => rfl, ?_⟩
      rw [abnRawSuffixProd_of_not_lt W b₀ 0 hnlt]
      exact one_ne_zero
  | succ d ih =>
      intro b₀
      by_cases hlt : k + 1 < D
      · obtain ⟨b₁, y₁, hb₁_agree, hne₁⟩ := ih (k + 1) (by omega) b₀
        by_cases hk2 : k + 2 < D
        · let u_target : ABNOut n := fun j => b₁ (⟨k + 2, hk2⟩, j, 0)
          have hWh : (W ⟨k + 1, hlt⟩)ᴴ ∈ Matrix.unitaryGroup (ABNOut n) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_conjTranspose]
            exact Matrix.mem_unitaryGroup_iff.mp (hW ⟨k + 1, hlt⟩)
          obtain ⟨v_col, hv_ne⟩ := exists_ne_zero_entry_of_unitary hWh u_target
          have hW_ne : W ⟨k + 1, hlt⟩ u_target v_col ≠ 0 := by
            intro hc
            apply hv_ne
            simp [Matrix.conjTranspose_apply, hc]
          let b₂ : ABNBulk n D := fun t =>
            if t.1.1 = k + 1 ∧ t.2.2 = 1 then v_col t.2.1 else b₁ t
          refine ⟨b₂, y₁, ?_, ?_⟩
          · intro l w h hcond
            have hnot : ¬ (l.1 = k + 1 ∧ h = 1) := by
              rintro ⟨hl, hh⟩
              rcases hcond with hle | ⟨_, hh0⟩
              · omega
              · rw [hh] at hh0; exact absurd hh0 (by decide)
            dsimp [b₂]; rw [if_neg hnot]
            exact hb₁_agree l w h (by rcases hcond with h1 | ⟨h2, _⟩ <;> [left; left] <;> omega)
          · rw [abnRawSuffixProd_of_lt W b₂ y₁ hlt]
            simp only [hk2, ↓reduceDIte]
            have hsuf_eq : abnRawSuffixProd W b₂ y₁ (k + 1) = abnRawSuffixProd W b₁ y₁ (k + 1) := by
              refine abnRawSuffixProd_congr W (k + 1) rfl fun l w h hcond => ?_
              have hnot : ¬ (l.1 = k + 1 ∧ h = 1) := by
                rintro ⟨hl, _⟩
                rcases hcond with h1 | ⟨h2, _⟩ <;> omega
              dsimp [b₂]; rw [if_neg hnot]
            have h0_eq : (fun j => b₂ (⟨k + 2, hk2⟩, j, 0)) = u_target := by
              funext j; dsimp [b₂, u_target]
              have hnot : ¬ (k + 2 = k + 1 ∧ (0 : Fin 2) = 1) := by omega
              rw [if_neg hnot]
            have h1_eq : (fun j => b₂ (⟨k + 1, hlt⟩, j, 1)) = v_col := by
              funext j; dsimp [b₂]; simp
            rw [hsuf_eq, h0_eq, h1_eq]
            exact mul_ne_zero hne₁ hW_ne
        · -- `k + 1 = D - 1`: `b₁` isn't even needed above `k + 1`; pick `v_col` and `y₂` so `W y₂ v_col ≠ 0`!
          obtain ⟨y₂, hy_ne⟩ := exists_ne_zero_entry_of_unitary (hW ⟨k + 1, hlt⟩)
            (fun j => b₀ (⟨k + 1, hlt⟩, j, 1))
          refine ⟨b₀, y₂, fun _ _ _ _ => rfl, ?_⟩
          rw [abnRawSuffixProd_of_lt W b₀ y₂ hlt]
          simp only [hk2, ↓reduceDIte]
          rw [abnRawSuffixProd_of_not_lt W b₀ y₂ hk2, one_mul]
          exact hy_ne
      · refine ⟨b₀, 0, fun _ _ _ _ => rfl, ?_⟩
        rw [abnRawSuffixProd_of_not_lt W b₀ 0 hlt]
        exact one_ne_zero

private theorem abnRawSuffixProd_mul_rawStepHistory {n D : ℕ}
    (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ) (hD : 0 < D) (ξ : ABNOut n → ℂ)
    (b : ABNBulk n D) (y : ABNOut n) :
    ∀ (k : ℕ) (hk : k + 1 ≤ D),
      abnRawSuffixProd W b y k *
        abnRawStepHistory W ξ k hk b
          (if hk1 : k + 1 < D then fun j => b (⟨k + 1, hk1⟩, j, 0) else y) =
      abnRawHistoryVec W hD ξ (b, y) := by
  intro k
  induction h : D - 1 - k generalizing k with
  | zero =>
      intro hk
      have hkeq : k = D - 1 := by omega
      subst hkeq
      have hnlt : ¬ (D - 1 + 1 < D) := by omega
      rw [abnRawSuffixProd_of_not_lt W b y hnlt, one_mul]
      simp only [hnlt, ↓reduceDIte]
      rfl
  | succ d ih =>
      intro hk
      have hlt : k + 1 < D := by omega
      rw [abnRawSuffixProd_of_lt W b y hlt]
      simp only [hlt, ↓reduceDIte]
      have hstep :
          (if hk2 : k + 2 < D then
            W ⟨k + 1, hlt⟩ (fun j => b (⟨k + 2, hk2⟩, j, 0)) (fun j => b (⟨k + 1, hlt⟩, j, 1))
           else
            W ⟨k + 1, hlt⟩ y (fun j => b (⟨k + 1, hlt⟩, j, 1))) *
          abnRawStepHistory W ξ k hk b (fun j => b (⟨k + 1, hlt⟩, j, 0)) =
          abnRawStepHistory W ξ (k + 1) hlt b
            (if hk2 : k + 2 < D then fun j => b (⟨k + 2, hk2⟩, j, 0) else y) := by
        split_ifs with hk2 <;> rfl
      rw [mul_assoc, hstep]
      exact ih (k + 1) (by omega) hlt

private theorem list_sum_nonneg_of_all {α : Type} (f : α → ℝ) :
    ∀ (G : List α), (∀ x ∈ G, 0 ≤ f x) → 0 ≤ (G.map f).sum
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (h x List.mem_cons_self)
        (list_sum_nonneg_of_all f xs fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem list_le_sum_of_mem_nonneg {α : Type} (f : α → ℝ) {x : α} :
    ∀ (G : List α), (∀ y ∈ G, 0 ≤ f y) → x ∈ G → f x ≤ (G.map f).sum
  | [], _, hm => by cases hm
  | x₀ :: xs, h, hm => by
      simp only [List.map_cons, List.sum_cons]
      have hxs := list_sum_nonneg_of_all f xs fun y hy => h y (List.mem_cons_of_mem x₀ hy)
      rcases List.mem_cons.mp hm with rfl | hms
      · linarith
      · have hx₀ := h x₀ List.mem_cons_self
        have hih := list_le_sum_of_mem_nonneg f xs (fun y hy => h y (List.mem_cons_of_mem x₀ hy)) hms
        linarith

/-- **Converse Injective-PEPS Kernel Theorem (`ABN24` §2.2):**
Whenever `0 < δ` and every circuit layer is `IsWirePartitionLayer`, every zero-energy state `Φ` of
`abnHParent hD a layers δ` has the exact shifted-EPR PEPS representation
`Φ = abnPEPSVec layers δ ξ` for an `ABNInitValid a ξ`. -/
theorem exists_initValid_of_expVal_abnHParent_eq_zero {n D : ℕ} (hD : 0 < D) (a : ℕ)
    {layers : Fin D → List (ABNTwoQubitGate n)}
    (hpart : ∀ ℓ : Fin D, IsWirePartitionLayer (layers ℓ))
    {δ : ℝ} (hδ : 0 < δ)
    {Φ : ABNVec n D} (h0 : expVal (abnHParent hD a layers δ) Φ = 0) :
    ∃ ξ : ABNOut n → ℂ, ABNInitValid a ξ ∧ Φ = abnPEPSVec layers δ ξ := by
  let W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ := fun ℓ => abnLayerUnitary (layers ℓ)
  have hW : ∀ ℓ : Fin D, W ℓ ∈ Matrix.unitaryGroup (ABNOut n) ℂ :=
    fun ℓ => abnLayerUnitary_mem_unitaryGroup (hpart ℓ)
  -- Extract individual check annihilation from `expVal (abnHParent ...) Φ = 0`
  have hIn_nn : ∀ j : Fin n, 0 ≤ expVal (if j.1 < a then abnSingleInTerm hD j δ else 0) Φ := by
    intro j; split_ifs
    · rw [show abnSingleInTerm hD j δ = _ from abnInTerm_eq_sq ⟨0, hD⟩ j δ]
      exact expVal_conjTranspose_mul_self_nonneg _ Φ
    · simp [expVal]
  have hGate_nn : ∀ (ℓ : Fin D) (g : ABNTwoQubitGate n), g ∈ layers ℓ →
      0 ≤ expVal (abnGatePropTerm ℓ g δ) Φ := by
    intro ℓ g hg
    have hU := (hpart ℓ).1 g hg
    by_cases hlt : ℓ.1 + 1 < D
    · rw [abnGatePropTerm_of_lt_eq_sq ℓ hlt g hU δ]
      exact expVal_conjTranspose_mul_self_nonneg _ Φ
    · rw [abnGatePropTerm_of_not_lt_eq_sq ℓ hlt g hU δ]
      exact expVal_conjTranspose_mul_self_nonneg _ Φ
  have hLayer_nn : ∀ ℓ : Fin D,
      0 ≤ expVal (((layers ℓ).map fun g => abnGatePropTerm ℓ g δ).sum) Φ := by
    intro ℓ
    rw [expVal_list_sum, List.map_map]
    have hlist : ∀ (G : List (ABNTwoQubitGate n)),
        (∀ g ∈ G, 0 ≤ expVal (abnGatePropTerm ℓ g δ) Φ) →
        0 ≤ (G.map ((fun M => expVal M Φ) ∘ fun g => abnGatePropTerm ℓ g δ)).sum := by
      intro G
      induction G with
      | nil => intro _; simp
      | cons g Gs ih =>
          intro hG; simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          linarith [hG g List.mem_cons_self, ih (fun g' hg' => hG g' (List.mem_cons_of_mem g hg'))]
    exact hlist (layers ℓ) (hGate_nn ℓ)
  have hparent_split : expVal (abnHParent hD a layers δ) Φ =
      (∑ j : Fin n, expVal (if j.1 < a then abnSingleInTerm hD j δ else 0) Φ) +
      (∑ ℓ : Fin D, expVal (((layers ℓ).map fun g => abnGatePropTerm ℓ g δ).sum) Φ) := by
    unfold abnHParent abnHIn abnSingleInTerm
    rw [expVal_add, expVal_sum, expVal_sum]
  rw [hparent_split] at h0
  have hsum1_nn : 0 ≤ ∑ j : Fin n, expVal (if j.1 < a then abnSingleInTerm hD j δ else 0) Φ :=
    Finset.sum_nonneg fun j _ => hIn_nn j
  have hsum2_nn : 0 ≤ ∑ ℓ : Fin D, expVal (((layers ℓ).map fun g => abnGatePropTerm ℓ g δ).sum) Φ :=
    Finset.sum_nonneg fun ℓ _ => hLayer_nn ℓ
  have hIn_zero : ∀ j : Fin n, j.1 < a → abnSingleInTerm hD j δ *ᵥ Φ = 0 := by
    intro j hj
    have hj_exp : expVal (abnSingleInTerm hD j δ) Φ = 0 := by
      have hle : expVal (if j.1 < a then abnSingleInTerm hD j δ else 0) Φ ≤ 0 := by
        have h1 := Finset.single_le_sum (fun j' _ => hIn_nn j') (Finset.mem_univ j)
        linarith
      rw [if_pos hj] at hle
      have hnn := hIn_nn j; rw [if_pos hj] at hnn
      linarith
    have hHerm : (abnSingleInTerm hD j δ)ᴴ = abnSingleInTerm hD j δ := by
      rw [show abnSingleInTerm hD j δ = _ from abnInTerm_eq_sq ⟨0, hD⟩ j δ,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hPSD : ∀ ψ, 0 ≤ expVal (abnSingleInTerm hD j δ) ψ := fun ψ => by
      rw [show abnSingleInTerm hD j δ = _ from abnInTerm_eq_sq ⟨0, hD⟩ j δ]
      exact expVal_conjTranspose_mul_self_nonneg _ ψ
    exact mulVec_eq_zero_of_hermitian_psd_expVal_zero hHerm hPSD hj_exp
  have hGate_zero : ∀ (ℓ : Fin D) (g : ABNTwoQubitGate n),
      g ∈ layers ℓ → abnGatePropTerm ℓ g δ *ᵥ Φ = 0 := by
    intro ℓ g hg
    have hℓ_exp : expVal (((layers ℓ).map fun g' => abnGatePropTerm ℓ g' δ).sum) Φ = 0 := by
      have h1 := Finset.single_le_sum (fun ℓ' _ => hLayer_nn ℓ') (Finset.mem_univ ℓ)
      linarith [hLayer_nn ℓ]
    rw [expVal_list_sum, List.map_map] at hℓ_exp
    have hlist_le : ∀ (G : List (ABNTwoQubitGate n)),
        (∀ g' ∈ G, 0 ≤ expVal (abnGatePropTerm ℓ g' δ) Φ) →
        g ∈ G →
        expVal (abnGatePropTerm ℓ g δ) Φ ≤
          (G.map ((fun M => expVal M Φ) ∘ fun g' => abnGatePropTerm ℓ g' δ)).sum :=
      fun G hG hm => list_le_sum_of_mem_nonneg
        ((fun M => expVal M Φ) ∘ fun g' => abnGatePropTerm ℓ g' δ) G hG hm
    have hg_exp : expVal (abnGatePropTerm ℓ g δ) Φ = 0 :=
      le_antisymm ((hlist_le (layers ℓ) (hGate_nn ℓ) hg).trans hℓ_exp.le) (hGate_nn ℓ g hg)
    have hU := (hpart ℓ).1 g hg
    have hHerm : (abnGatePropTerm ℓ g δ)ᴴ = abnGatePropTerm ℓ g δ := by
      by_cases hlt : ℓ.1 + 1 < D
      · rw [abnGatePropTerm_of_lt_eq_sq ℓ hlt g hU δ, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      · rw [abnGatePropTerm_of_not_lt_eq_sq ℓ hlt g hU δ, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
    have hPSD : ∀ ψ, 0 ≤ expVal (abnGatePropTerm ℓ g δ) ψ := fun ψ => by
      by_cases hlt : ℓ.1 + 1 < D
      · rw [abnGatePropTerm_of_lt_eq_sq ℓ hlt g hU δ]
        exact expVal_conjTranspose_mul_self_nonneg _ ψ
      · rw [abnGatePropTerm_of_not_lt_eq_sq ℓ hlt g hU δ]
        exact expVal_conjTranspose_mul_self_nonneg _ ψ
    exact mulVec_eq_zero_of_hermitian_psd_expVal_zero hHerm hPSD hg_exp
  -- Set `Θ := abnLambdaUniv δ *ᵥ Φ` and reconstruct step-by-step from `k = D - 1` down to `0`
  set Θ : ABNVec n D := abnLambdaUniv δ *ᵥ Φ
  rcases abnCheck_ker_iff_lambdaUniv hD hδ Φ with ⟨hKerIn, hKerBulk, hKerFinal⟩
  have hΘ_in : ∀ (j : Fin n), j.1 < a → ∀ x : ABNSystem n D, x.1 (⟨0, hD⟩, j, 0) = 1 → Θ x = 0 := by
    intro j hj x hx1
    have hv := congrFun (hKerIn j |>.mp (hIn_zero j hj)) x
    simp only [Matrix.mulVec_diagonal, hx1, ↓reduceIte, one_mul, Pi.zero_apply] at hv
    exact hv
  have hΘ_bulk : ∀ (ℓ : Fin D) (hlt : ℓ.1 + 1 < D) (g : ABNTwoQubitGate n),
      g ∈ layers ℓ → ∀ x : ABNSystem n D, (abnBulkChoiProj ℓ hlt g *ᵥ Θ) x = Θ x := by
    intro ℓ hlt g hg x
    have hv := congrFun (hKerBulk ℓ hlt g ((hpart ℓ).1 g hg) |>.mp (hGate_zero ℓ g hg)) x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hv
    exact hv.symm
  have hΘ_final : ∀ (g : ABNTwoQubitGate n),
      let ℓlast : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
      g ∈ layers ℓlast → ∀ x : ABNSystem n D, (abnFinalChoiProj ℓlast g *ᵥ Θ) x = Θ x := by
    intro g ℓlast hg x
    have hnlt : ¬ (ℓlast.1 + 1 < D) := by dsimp [ℓlast]; omega
    have hv := congrFun (hKerFinal ℓlast hnlt g ((hpart ℓlast).1 g hg) |>.mp (hGate_zero ℓlast g hg)) x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hv
    exact hv.symm
  -- Downward induction on `k` (`k + 1 ≤ D`): `Θ (b, y) = abnRawSuffixProd W b y k * Θ_k b (target_k b y)`
  have hdesc : ∀ (m : ℕ), m ≤ D - 1 →
      let k := D - 1 - m
      ∃ Θ_k : ABNBulk n D → ABNOut n → ℂ,
        (∀ (b₁ b₂ : ABNBulk n D) (z : ABNOut n),
          (∀ (l : Fin D) (w : Fin n) (h : Fin 2), l.1 ≤ k → b₁ (l, w, h) = b₂ (l, w, h)) →
          Θ_k b₁ z = Θ_k b₂ z) ∧
        (∀ (b : ABNBulk n D) (y : ABNOut n),
          Θ (b, y) =
            abnRawSuffixProd W b y k *
              Θ_k b (if hk1 : k + 1 < D then fun j => b (⟨k + 1, hk1⟩, j, 0) else y)) := by
    intro m
    induction m with
    | zero =>
        intro _
        dsimp only [Nat.sub_zero]
        refine ⟨fun b z => Θ (b, z), fun b₁ b₂ z hb => ?_, fun b y => ?_⟩
        · congr 1
          funext ⟨l, w, h⟩
          have hl2 := l.2
          exact hb l w h (by omega)
        · have hnlt : ¬ (D - 1 + 1 < D) := by omega
          rw [abnRawSuffixProd_of_not_lt W b y hnlt, one_mul]
          simp [hnlt]
    | succ m' ih =>
        intro hm
        have hm' : m' ≤ D - 1 := Nat.le_of_succ_le hm
        obtain ⟨Θ_prev, hΘ_prev_indep, hΘ_prev_eq⟩ := ih hm'
        set k := D - 1 - (m' + 1)
        have hprev_eq : D - 1 - m' = k + 1 := by omega
        rw [hprev_eq] at hΘ_prev_indep hΘ_prev_eq
        have hlt : k + 1 < D := by omega
        let ℓ₁ : Fin D := ⟨k + 1, hlt⟩
        -- Factor `Θ_prev` across layer `ℓ₁ = ⟨k + 1, hlt⟩`!
        let setB1 : ABNBulk n D → ABNOut n → ABNBulk n D := fun b v t =>
          if t.1 = ℓ₁ ∧ t.2.2 = 1 then v t.2.1 else b t
        let F_layer : ABNBulk n D → ABNOut n → ABNOut n → ℂ := fun b u v =>
          Θ_prev (setB1 b v) u
        have hF_choi : ∀ (b : ABNBulk n D), ∀ g ∈ layers ℓ₁, ∀ u v : ABNOut n,
            projGateChoi g (F_layer b) u v = F_layer b u v := by
          intro b g hg u v
          -- Choose `b_top, y_top` agreeing with `setB1 b v` on `l ≤ k + 1` and `(k + 2, ·, 0) = u` (or `y_top = u` if `k + 1 = D - 1`) with nonzero `abnRawSuffixProd W _ _ (k + 1)`!
          by_cases hk2 : k + 2 < D
          · have hk2' : ℓ₁.1 + 1 < D := hk2
            let ℓ₂ : Fin D := ⟨ℓ₁.1 + 1, hk2'⟩
            let b_seed : ABNBulk n D := fun t =>
              if t.1 = ℓ₂ ∧ t.2.2 = 0 then u t.2.1 else setB1 b v t
            obtain ⟨b_top, y_top, hb_top_agree, hsuf_ne⟩ :=
              exists_abnRawSuffixProd_ne_zero hW (k + 1) b_seed
            have hbulk_eq := hΘ_bulk ℓ₁ hk2' g hg (b_top, y_top)
            have hll' : ℓ₁ ≠ ℓ₂ := fun e => by have := congrArg Fin.val e; dsimp [ℓ₁, ℓ₂] at this; omega
            have hchoi16 : (abnBulkChoiProj ℓ₁ hk2' g *ᵥ Θ) (b_top, y_top) =
                (4⁻¹ : ℂ) *
                  g.U (b_top (ℓ₂, g.j₁, 0), b_top (ℓ₂, g.j₂, 0))
                      (b_top (ℓ₁, g.j₁, 1), b_top (ℓ₁, g.j₂, 1)) *
                  ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
                    star (g.U c a) * Θ (setBulkChoi ℓ₁ hk2' g (b_top, y_top) (c, a)) := by
              simp only [Matrix.mulVec, dotProduct, abnBulkChoiProj, Matrix.of_apply]
              rw [sum_univ_of_injective_support (setBulkChoi_injective ℓ₁ hk2' g (b_top, y_top))]
              · rw [Fintype.sum_prod_type, Finset.mul_sum]
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
                have hcond : y_top = (setBulkChoi ℓ₁ hk2' g (b_top, y_top) (c, a)).2 ∧
                    ∀ (l : Fin D) (w : Fin n) (h : Fin 2),
                      (l, w, h) ≠ (ℓ₁, g.j₁, 1) → (l, w, h) ≠ (ℓ₁, g.j₂, 1) →
                      (l, w, h) ≠ (ℓ₂, g.j₁, 0) → (l, w, h) ≠ (ℓ₂, g.j₂, 0) →
                      b_top (l, w, h) = (setBulkChoi ℓ₁ hk2' g (b_top, y_top) (c, a)).1 (l, w, h) :=
                  ⟨rfl, fun l w h e1 e2 e3 e4 =>
                    (setBulkChoi_fst_of_ne ℓ₁ hk2' g (b_top, y_top) (c, a) (l, w, h) e1 e2 e3 e4).symm⟩
                rw [if_pos hcond]
                rcases setBulkChoi_eval ℓ₁ hk2' g (b_top, y_top) c a with ⟨hc1, hc2, ha1, ha2⟩
                rw [hc1, hc2, ha1, ha2]; ring
              · intro z hne
                have hcond : y_top = z.2 ∧ ∀ (l : Fin D) (w : Fin n) (h : Fin 2),
                    (l, w, h) ≠ (ℓ₁, g.j₁, 1) → (l, w, h) ≠ (ℓ₁, g.j₂, 1) →
                    (l, w, h) ≠ (ℓ₂, g.j₁, 0) → (l, w, h) ≠ (ℓ₂, g.j₂, 0) →
                    b_top (l, w, h) = z.1 (l, w, h) := by
                  by_contra hc; rw [if_neg hc, zero_mul] at hne; exact hne rfl
                refine ⟨((z.1 (ℓ₂, g.j₁, 0), z.1 (ℓ₂, g.j₂, 0)), (z.1 (ℓ₁, g.j₁, 1), z.1 (ℓ₁, g.j₂, 1))), ?_⟩
                apply Prod.ext
                · funext t; unfold setBulkChoi; dsimp only
                  split_ifs with e1 e2 e3 e4
                  · rw [e1]
                  · rw [e2]
                  · rw [e3]
                  · rw [e4]
                  · exact hcond.2 t.1 t.2.1 t.2.2 e1 e2 e3 e4
                · exact hcond.1
            rw [hchoi16] at hbulk_eq
            have hb_top_u : (fun j => b_top (ℓ₂, j, 0)) = u := by
              funext j
              rw [hb_top_agree ℓ₂ j 0 (Or.inr ⟨rfl, rfl⟩)]
              simp [b_seed]
            have hb_top_v : (fun j => b_top (ℓ₁, j, 1)) = v := by
              funext j
              rw [hb_top_agree ℓ₁ j 1 (Or.inl (le_refl _))]
              dsimp [b_seed, setB1]
              have hne : ¬ (ℓ₁ = ℓ₂ ∧ (1 : Fin 2) = 0) := fun hc => hll' hc.1
              rw [if_neg hne]; simp
            have hrhs_val : Θ (b_top, y_top) =
                abnRawSuffixProd W b_top y_top (k + 1) * F_layer b u v := by
              rw [hΘ_prev_eq b_top y_top]
              simp only [hk2, ↓reduceDIte]
              have hℓ2_eq : (⟨k + 1 + 1, hk2⟩ : Fin D) = ℓ₂ := rfl
              rw [hℓ2_eq, hb_top_u]
              congr 1
              refine hΘ_prev_indep b_top (setB1 b v) u fun l w h hle => ?_
              rw [hb_top_agree l w h (Or.inl hle)]
              dsimp [b_seed]
              have hne : ¬ (l = ℓ₂ ∧ h = 0) := fun hc => by
                have := congrArg Fin.val hc.1; dsimp [ℓ₂, ℓ₁] at this; omega
              rw [if_neg hne]
            have hlhs_term : ∀ c a : Fin 2 × Fin 2,
                Θ (setBulkChoi ℓ₁ hk2' g (b_top, y_top) (c, a)) =
                abnRawSuffixProd W b_top y_top (k + 1) *
                  F_layer b (setOnPair g.j₁ g.j₂ u c) (setOnPair g.j₁ g.j₂ v a) := by
              intro c a
              let z_ca := setBulkChoi ℓ₁ hk2' g (b_top, y_top) (c, a)
              change Θ (z_ca.1, z_ca.2) = _
              rw [hΘ_prev_eq z_ca.1 z_ca.2]
              simp only [hk2, ↓reduceDIte]
              have hsuf_ca : abnRawSuffixProd W z_ca.1 z_ca.2 (k + 1) =
                  abnRawSuffixProd W b_top y_top (k + 1) := by
                refine abnRawSuffixProd_congr W (k + 1) rfl fun l w h hcond => ?_
                exact setBulkChoi_fst_of_ne ℓ₁ hk2' g (b_top, y_top) (c, a) (l, w, h)
                  (fun e => by
                    have hl := congrArg (Fin.val ∘ Prod.fst) e; dsimp [ℓ₁] at hl
                    rcases hcond with h1 | ⟨h2, _⟩ <;> omega)
                  (fun e => by
                    have hl := congrArg (Fin.val ∘ Prod.fst) e; dsimp [ℓ₁] at hl
                    rcases hcond with h1 | ⟨h2, _⟩ <;> omega)
                  (fun e => by
                    have hl := congrArg (Fin.val ∘ Prod.fst) e
                    have hh := (Prod.mk.inj (Prod.mk.inj e).2).2
                    dsimp [ℓ₁] at hl
                    rcases hcond with h1 | ⟨_, hh1⟩
                    · omega
                    · rw [hh] at hh1; exact absurd hh1 (by decide))
                  (fun e => by
                    have hl := congrArg (Fin.val ∘ Prod.fst) e
                    have hh := (Prod.mk.inj (Prod.mk.inj e).2).2
                    dsimp [ℓ₁] at hl
                    rcases hcond with h1 | ⟨_, hh1⟩
                    · omega
                    · rw [hh] at hh1; exact absurd hh1 (by decide))
              have hu_ca : (fun j => z_ca.1 (⟨k + 1 + 1, hk2⟩, j, 0)) = setOnPair g.j₁ g.j₂ u c := by
                have h1 := setBulkChoi_slice_upper0 ℓ₁ hk2' g (b_top, y_top) c a
                rw [hb_top_u] at h1
                exact h1
              rw [hsuf_ca, hu_ca]
              congr 1
              refine hΘ_prev_indep z_ca.1 (setB1 b (setOnPair g.j₁ g.j₂ v a)) _ fun l w h hle => ?_
              by_cases hl1 : l = ℓ₁ ∧ h = 1
              · rcases hl1 with ⟨rfl, rfl⟩
                dsimp [setB1]
                simp only [and_self, ↓reduceIte]
                have h2 := congrFun (setBulkChoi_slice_lower1 ℓ₁ hk2' g (b_top, y_top) c a) w
                rw [hb_top_v] at h2
                exact h2
              · have hz_eq : z_ca.1 (l, w, h) = b_top (l, w, h) :=
                  setBulkChoi_fst_of_ne ℓ₁ hk2' g (b_top, y_top) (c, a) (l, w, h)
                    (fun e => hl1 ⟨(Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj e).2).2⟩)
                    (fun e => hl1 ⟨(Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj e).2).2⟩)
                    (fun e => by have := congrArg (Fin.val ∘ Prod.fst) e; dsimp [ℓ₁] at this; omega)
                    (fun e => by have := congrArg (Fin.val ∘ Prod.fst) e; dsimp [ℓ₁] at this; omega)
                rw [hz_eq, hb_top_agree l w h (Or.inl hle)]
                dsimp [b_seed, setB1]
                have hne2 : ¬ (l = ℓ₂ ∧ h = 0) := fun hc => by
                  have := congrArg Fin.val hc.1; dsimp [ℓ₂, ℓ₁] at this; omega
                rw [if_neg hne2, if_neg hl1, if_neg hl1]
            simp_rw [hlhs_term] at hbulk_eq
            rw [hrhs_val] at hbulk_eq
            have hu1 : b_top (ℓ₂, g.j₁, 0) = u g.j₁ := congrFun hb_top_u g.j₁
            have hu2 : b_top (ℓ₂, g.j₂, 0) = u g.j₂ := congrFun hb_top_u g.j₂
            have hv1 : b_top (ℓ₁, g.j₁, 1) = v g.j₁ := congrFun hb_top_v g.j₁
            have hv2 : b_top (ℓ₁, g.j₂, 1) = v g.j₂ := congrFun hb_top_v g.j₂
            rw [hu1, hu2, hv1, hv2] at hbulk_eq
            have hpull :
                (4⁻¹ : ℂ) * g.U (u g.j₁, u g.j₂) (v g.j₁, v g.j₂) *
                  (∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
                    star (g.U c a) *
                      (abnRawSuffixProd W b_top y_top (k + 1) *
                        F_layer b (setOnPair g.j₁ g.j₂ u c) (setOnPair g.j₁ g.j₂ v a))) =
                abnRawSuffixProd W b_top y_top (k + 1) * projGateChoi g (F_layer b) u v := by
              unfold projGateChoi
              exact sum16_pull_two _ _ _ _
            rw [hpull] at hbulk_eq
            exact mul_left_cancel₀ hsuf_ne hbulk_eq
          · -- `k + 1 = D - 1`: `ℓ₁ = ℓlast`, use `hΘ_final` directly!
            let ℓlast : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
            have hℓ_eq : ℓ₁ = ℓlast := Fin.ext (by dsimp [ℓ₁, ℓlast]; omega)
            have hg_last : g ∈ layers ℓlast := hℓ_eq ▸ hg
            have hfin_eq := hΘ_final g hg_last (setB1 b v, u)
            let setF16 : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ABNSystem n D := fun ca =>
              (fun t =>
                if t = (ℓlast, g.j₁, 1) then ca.2.1
                else if t = (ℓlast, g.j₂, 1) then ca.2.2
                else (setB1 b v) t,
               setOnPair g.j₁ g.j₂ u ca.1)
            have hchoi16 : (abnFinalChoiProj ℓlast g *ᵥ Θ) (setB1 b v, u) =
                (4⁻¹ : ℂ) *
                  g.U (u g.j₁, u g.j₂) ((setB1 b v) (ℓlast, g.j₁, 1), (setB1 b v) (ℓlast, g.j₂, 1)) *
                  ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
                    star (g.U c a) * Θ (setF16 (c, a)) := by
              simp only [Matrix.mulVec, dotProduct, abnFinalChoiProj, Matrix.of_apply]
              rw [sum_univ_of_injective_support (g := setF16)]
              · rw [Fintype.sum_prod_type, Finset.mul_sum]
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
                have hcond : (∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → u w = (setF16 (c, a)).2 w) ∧
                    ∀ (l : Fin D) (w : Fin n) (h : Fin 2),
                      (l, w, h) ≠ (ℓlast, g.j₁, 1) → (l, w, h) ≠ (ℓlast, g.j₂, 1) →
                      (setB1 b v) (l, w, h) = (setF16 (c, a)).1 (l, w, h) := by
                  refine ⟨fun w e1 e2 => ?_, fun l w h e1 e2 => ?_⟩
                  · dsimp [setF16, setOnPair]; simp [e1, e2]
                  · dsimp [setF16]; simp [e1, e2]
                rw [if_pos hcond]
                have hn12 : (ℓlast, g.j₂, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
                  fun h => g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
                have hc1 : (setF16 (c, a)).2 g.j₁ = c.1 := by simp [setF16, setOnPair]
                have hc2 : (setF16 (c, a)).2 g.j₂ = c.2 := by simp [setF16, setOnPair, g.hne.symm]
                have ha1 : (setF16 (c, a)).1 (ℓlast, g.j₁, 1) = a.1 := by simp [setF16]
                have ha2 : (setF16 (c, a)).1 (ℓlast, g.j₂, 1) = a.2 := by simp [setF16, hn12]
                rw [hc1, hc2, ha1, ha2]; ring
              · rintro ⟨⟨c₁, c₂⟩, ⟨a₁, a₂⟩⟩ ⟨⟨d₁, d₂⟩, ⟨e₁, e₂⟩⟩ heq
                have hc1 := congrFun (congrArg Prod.snd heq) g.j₁
                have hc2 := congrFun (congrArg Prod.snd heq) g.j₂
                have ha1 := congrFun (congrArg Prod.fst heq) (ℓlast, g.j₁, 1)
                have ha2 := congrFun (congrArg Prod.fst heq) (ℓlast, g.j₂, 1)
                have hn12 : (ℓlast, g.j₂, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
                  fun h => g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
                simp only [setF16, setOnPair, ↓reduceIte, g.hne.symm, hn12] at hc1 hc2 ha1 ha2
                exact Prod.ext (Prod.ext hc1 hc2) (Prod.ext ha1 ha2)
              · intro z hne
                have hcond : (∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → u w = z.2 w) ∧
                    ∀ (l : Fin D) (w : Fin n) (h : Fin 2),
                      (l, w, h) ≠ (ℓlast, g.j₁, 1) → (l, w, h) ≠ (ℓlast, g.j₂, 1) →
                      (setB1 b v) (l, w, h) = z.1 (l, w, h) := by
                  by_contra hc; rw [if_neg hc, zero_mul] at hne; exact hne rfl
                refine ⟨((z.2 g.j₁, z.2 g.j₂), (z.1 (ℓlast, g.j₁, 1), z.1 (ℓlast, g.j₂, 1))), ?_⟩
                apply Prod.ext
                · funext t; dsimp [setF16]
                  split_ifs with e1 e2
                  · rw [e1]
                  · rw [e2]
                  · exact hcond.2 t.1 t.2.1 t.2.2 e1 e2
                · funext w; dsimp [setF16, setOnPair]
                  split_ifs with e1 e2
                  · rw [e1]
                  · rw [e2]
                  · exact hcond.1 w e1 e2
            rw [hchoi16] at hfin_eq
            have hv1 : (setB1 b v) (ℓlast, g.j₁, 1) = v g.j₁ := by
              dsimp [setB1]; rw [← hℓ_eq]; simp
            have hv2 : (setB1 b v) (ℓlast, g.j₂, 1) = v g.j₂ := by
              dsimp [setB1]; rw [← hℓ_eq]; simp
            have hΘ_to_F : ∀ (b' : ABNBulk n D) (y' : ABNOut n), Θ (b', y') = Θ_prev b' y' := by
              intro b' y'
              rw [hΘ_prev_eq b' y', abnRawSuffixProd_of_not_lt W b' y' hk2, one_mul]
              simp [hk2]
            rw [hv1, hv2, hΘ_to_F] at hfin_eq
            have hF_term : ∀ c a : Fin 2 × Fin 2,
                Θ (setF16 (c, a)) = F_layer b (setOnPair g.j₁ g.j₂ u c) (setOnPair g.j₁ g.j₂ v a) := by
              intro c a
              change Θ ((setF16 (c, a)).1, (setF16 (c, a)).2) = _
              rw [hΘ_to_F]
              refine hΘ_prev_indep _ _ _ fun l w h _ => ?_
              dsimp [setF16, setB1, setOnPair]
              by_cases hl : l = ℓ₁ ∧ h = 1
              · rcases hl with ⟨rfl, rfl⟩
                simp only [and_self, ↓reduceIte, hℓ_eq]
                by_cases hw1 : w = g.j₁
                · subst hw1; simp
                · by_cases hw2 : w = g.j₂
                  · subst hw2
                    have hn1 : (ℓlast, g.j₂, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
                      fun e => g.hne (Prod.mk.inj (Prod.mk.inj e).2).1.symm
                    simp [hw1, hn1]
                  · have hn1 : (ℓlast, w, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
                      fun e => hw1 (Prod.mk.inj (Prod.mk.inj e).2).1
                    have hn2 : (ℓlast, w, (1 : Fin 2)) ≠ (ℓlast, g.j₂, 1) :=
                      fun e => hw2 (Prod.mk.inj (Prod.mk.inj e).2).1
                    simp [hw1, hw2, hn1, hn2]
              · have hn1 : (l, w, h) ≠ (ℓlast, g.j₁, 1) := fun e =>
                  hl ⟨(Prod.mk.inj e).1.trans hℓ_eq.symm, (Prod.mk.inj (Prod.mk.inj e).2).2⟩
                have hn2 : (l, w, h) ≠ (ℓlast, g.j₂, 1) := fun e =>
                  hl ⟨(Prod.mk.inj e).1.trans hℓ_eq.symm, (Prod.mk.inj (Prod.mk.inj e).2).2⟩
                simp [hl, hn1, hn2]
            simp_rw [hF_term] at hfin_eq
            exact hfin_eq
        -- Now define `Θ_k b z` by overriding `(ℓ₁, ·, 0)` with `z` in `avgGateListChoi (layers ℓ₁) (F_layer _) 0 0`!
        let setB0 : ABNBulk n D → ABNOut n → ABNBulk n D := fun b z t =>
          if t.1 = ℓ₁ ∧ t.2.2 = 0 then z t.2.1 else b t
        let Θ_k : ABNBulk n D → ABNOut n → ℂ := fun b z =>
          avgGateListChoi (layers ℓ₁) (F_layer (setB0 b z)) 0 0
        refine ⟨Θ_k, ?_, ?_⟩
        · intro b₁ b₂ z hb
          have hFeq : F_layer (setB0 b₁ z) = F_layer (setB0 b₂ z) := by
            funext u v
            dsimp [F_layer]
            refine hΘ_prev_indep _ _ u fun l w h hle => ?_
            dsimp [setB1, setB0]
            by_cases h1 : l = ℓ₁ ∧ h = 1
            · simp [h1]
            · rw [if_neg h1, if_neg h1]
              by_cases h0 : l = ℓ₁ ∧ h = 0
              · simp [h0]
              · rw [if_neg h0, if_neg h0]
                have hlek : l.1 ≤ k := by
                  by_cases heq : l.1 = k + 1
                  · have hfin : l = ℓ₁ := Fin.ext heq
                    fin_cases h
                    · exact absurd ⟨hfin, rfl⟩ h0
                    · exact absurd ⟨hfin, rfl⟩ h1
                  · omega
                exact hb l w h hlek
          dsimp [Θ_k]
          rw [hFeq]
        · intro b y
          rw [hΘ_prev_eq b y, abnRawSuffixProd_of_lt W b y hlt]
          simp only [hlt, ↓reduceDIte]
          set u_top : ABNOut n :=
            if hk2 : k + 2 < D then fun j => b (⟨k + 2, hk2⟩, j, 0) else y
          have hfac := factor_of_all_projGateChoi (hpart ℓ₁) (hF_choi b)
            u_top (fun j => b (ℓ₁, j, 1))
          have hFL_eq : F_layer b u_top (fun j => b (ℓ₁, j, 1)) = Θ_prev b u_top := by
            dsimp [F_layer]
            refine hΘ_prev_indep _ b u_top fun l w h _ => ?_
            dsimp [setB1]
            split_ifs with hc
            · rcases hc with ⟨rfl, rfl⟩; rfl
            · rfl
          have hB0_self : F_layer (setB0 b (fun j => b (ℓ₁, j, 0))) = F_layer b := by
            funext u v; dsimp [F_layer]
            refine hΘ_prev_indep _ _ u fun l w h _ => ?_
            dsimp [setB1, setB0]
            split_ifs with h1 h0
            · rfl
            · rcases h0 with ⟨rfl, rfl⟩; rfl
            · rfl
          rw [← hFL_eq, hfac]
          have hw_split :
              (if hk2 : k + 2 < D then
                W ⟨k + 1, hlt⟩ (fun j => b (⟨k + 2, hk2⟩, j, 0)) (fun j => b (⟨k + 1, hlt⟩, j, 1))
               else
                W ⟨k + 1, hlt⟩ y (fun j => b (⟨k + 1, hlt⟩, j, 1))) =
              abnLayerUnitary (layers ℓ₁) u_top (fun j => b (ℓ₁, j, 1)) := by
            dsimp only [u_top, W, ℓ₁]
            split_ifs <;> rfl
          rw [hw_split]
          dsimp only [Θ_k, ℓ₁]
          rw [hB0_self]
          ring
  -- Instantiate `hdesc` at `m = D - 1` (`k = 0`)!
  obtain ⟨Θ_0, hΘ_0_indep, hΘ_0_eq⟩ := hdesc (D - 1) (le_refl _)
  simp only [Nat.sub_self, zero_add] at hΘ_0_indep hΘ_0_eq
  -- Factor `Θ_0` across layer `⟨0, hD⟩`!
  let ℓ0 : Fin D := ⟨0, hD⟩
  let setB1_0 : ABNBulk n D → ABNOut n → ABNBulk n D := fun b v t =>
    if t.1 = ℓ0 ∧ t.2.2 = 1 then v t.2.1 else b t
  let F0 : ABNBulk n D → ABNOut n → ABNOut n → ℂ := fun b u v => Θ_0 (setB1_0 b v) u
  have hF0_choi : ∀ (b : ABNBulk n D), ∀ g ∈ layers ℓ0, ∀ u v : ABNOut n,
      projGateChoi g (F0 b) u v = F0 b u v := by
    intro b g hg u v
    by_cases h1 : 1 < D
    · have h1' : ℓ0.1 + 1 < D := h1
      let ℓ₁ : Fin D := ⟨ℓ0.1 + 1, h1'⟩
      let b_seed : ABNBulk n D := fun t =>
        if t.1 = ℓ₁ ∧ t.2.2 = 0 then u t.2.1 else setB1_0 b v t
      obtain ⟨b_top, y_top, hb_top_agree, hsuf_ne⟩ :=
        exists_abnRawSuffixProd_ne_zero hW 0 b_seed
      have hbulk_eq := hΘ_bulk ℓ0 h1' g hg (b_top, y_top)
      have hll' : ℓ0 ≠ ℓ₁ := fun e => by have := congrArg Fin.val e; dsimp [ℓ0, ℓ₁] at this; omega
      have hchoi16 : (abnBulkChoiProj ℓ0 h1' g *ᵥ Θ) (b_top, y_top) =
          (4⁻¹ : ℂ) *
            g.U (b_top (ℓ₁, g.j₁, 0), b_top (ℓ₁, g.j₂, 0))
                (b_top (ℓ0, g.j₁, 1), b_top (ℓ0, g.j₂, 1)) *
            ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
              star (g.U c a) * Θ (setBulkChoi ℓ0 h1' g (b_top, y_top) (c, a)) := by
        simp only [Matrix.mulVec, dotProduct, abnBulkChoiProj, Matrix.of_apply]
        rw [sum_univ_of_injective_support (setBulkChoi_injective ℓ0 h1' g (b_top, y_top))]
        · rw [Fintype.sum_prod_type, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
          have hcond : y_top = (setBulkChoi ℓ0 h1' g (b_top, y_top) (c, a)).2 ∧
              ∀ (l : Fin D) (w : Fin n) (h : Fin 2),
                (l, w, h) ≠ (ℓ0, g.j₁, 1) → (l, w, h) ≠ (ℓ0, g.j₂, 1) →
                (l, w, h) ≠ (ℓ₁, g.j₁, 0) → (l, w, h) ≠ (ℓ₁, g.j₂, 0) →
                b_top (l, w, h) = (setBulkChoi ℓ0 h1' g (b_top, y_top) (c, a)).1 (l, w, h) :=
            ⟨rfl, fun l w h e1 e2 e3 e4 =>
              (setBulkChoi_fst_of_ne ℓ0 h1' g (b_top, y_top) (c, a) (l, w, h) e1 e2 e3 e4).symm⟩
          rw [if_pos hcond]
          rcases setBulkChoi_eval ℓ0 h1' g (b_top, y_top) c a with ⟨hc1, hc2, ha1, ha2⟩
          rw [hc1, hc2, ha1, ha2]; ring
        · intro z hne
          have hcond : y_top = z.2 ∧ ∀ (l : Fin D) (w : Fin n) (h : Fin 2),
              (l, w, h) ≠ (ℓ0, g.j₁, 1) → (l, w, h) ≠ (ℓ0, g.j₂, 1) →
              (l, w, h) ≠ (ℓ₁, g.j₁, 0) → (l, w, h) ≠ (ℓ₁, g.j₂, 0) →
              b_top (l, w, h) = z.1 (l, w, h) := by
            by_contra hc; rw [if_neg hc, zero_mul] at hne; exact hne rfl
          refine ⟨((z.1 (ℓ₁, g.j₁, 0), z.1 (ℓ₁, g.j₂, 0)), (z.1 (ℓ0, g.j₁, 1), z.1 (ℓ0, g.j₂, 1))), ?_⟩
          apply Prod.ext
          · funext t; unfold setBulkChoi; dsimp only
            split_ifs with e1 e2 e3 e4
            · rw [e1]
            · rw [e2]
            · rw [e3]
            · rw [e4]
            · exact hcond.2 t.1 t.2.1 t.2.2 e1 e2 e3 e4
          · exact hcond.1
      rw [hchoi16] at hbulk_eq
      have hb_top_u : (fun j => b_top (ℓ₁, j, 0)) = u := by
        funext j; rw [hb_top_agree ℓ₁ j 0 (Or.inr ⟨rfl, rfl⟩)]; simp [b_seed]
      have hb_top_v : (fun j => b_top (ℓ0, j, 1)) = v := by
        funext j; rw [hb_top_agree ℓ0 j 1 (Or.inl (le_refl 0))]
        dsimp only [b_seed, setB1_0]
        have hne : ¬ (ℓ0 = ℓ₁ ∧ (1 : Fin 2) = 0) := fun hc => hll' hc.1
        rw [if_neg hne, if_pos ⟨rfl, rfl⟩]
      have hrhs_val : Θ (b_top, y_top) = abnRawSuffixProd W b_top y_top 0 * F0 b u v := by
        rw [hΘ_0_eq b_top y_top]; simp only [h1, ↓reduceDIte]
        have hℓ1_eq : (⟨1, h1⟩ : Fin D) = ℓ₁ := rfl
        rw [hℓ1_eq, hb_top_u]; congr 1
        refine hΘ_0_indep b_top (setB1_0 b v) u fun l w h hle => ?_
        rw [hb_top_agree l w h (Or.inl hle)]
        dsimp [b_seed]
        have hne : ¬ (l = ℓ₁ ∧ h = 0) := fun hc => by
          have := congrArg Fin.val hc.1; dsimp [ℓ₁, ℓ0] at this; omega
        rw [if_neg hne]
      have hlhs_term : ∀ c a : Fin 2 × Fin 2,
          Θ (setBulkChoi ℓ0 h1' g (b_top, y_top) (c, a)) =
          abnRawSuffixProd W b_top y_top 0 *
            F0 b (setOnPair g.j₁ g.j₂ u c) (setOnPair g.j₁ g.j₂ v a) := by
        intro c a
        let z_ca := setBulkChoi ℓ0 h1' g (b_top, y_top) (c, a)
        change Θ (z_ca.1, z_ca.2) = _
        rw [hΘ_0_eq z_ca.1 z_ca.2]; simp only [h1, ↓reduceDIte]
        have hsuf_ca : abnRawSuffixProd W z_ca.1 z_ca.2 0 = abnRawSuffixProd W b_top y_top 0 := by
          refine abnRawSuffixProd_congr W 0 rfl fun l w h hcond => ?_
          exact setBulkChoi_fst_of_ne ℓ0 h1' g (b_top, y_top) (c, a) (l, w, h)
            (fun e => by have hl := congrArg (Fin.val ∘ Prod.fst) e; dsimp [ℓ0] at hl; rcases hcond with h' | ⟨h', _⟩ <;> omega)
            (fun e => by have hl := congrArg (Fin.val ∘ Prod.fst) e; dsimp [ℓ0] at hl; rcases hcond with h' | ⟨h', _⟩ <;> omega)
            (fun e => by
              have hl := congrArg (Fin.val ∘ Prod.fst) e
              have hh := (Prod.mk.inj (Prod.mk.inj e).2).2
              dsimp [ℓ0] at hl
              rcases hcond with h' | ⟨_, hh1⟩
              · omega
              · rw [hh] at hh1; exact absurd hh1 (by decide))
            (fun e => by
              have hl := congrArg (Fin.val ∘ Prod.fst) e
              have hh := (Prod.mk.inj (Prod.mk.inj e).2).2
              dsimp [ℓ0] at hl
              rcases hcond with h' | ⟨_, hh1⟩
              · omega
              · rw [hh] at hh1; exact absurd hh1 (by decide))
        have hu_ca : (fun j => z_ca.1 (⟨1, h1⟩, j, 0)) = setOnPair g.j₁ g.j₂ u c := by
          have h2 := setBulkChoi_slice_upper0 ℓ0 h1' g (b_top, y_top) c a
          rw [hb_top_u] at h2
          exact h2
        rw [hsuf_ca, hu_ca]; congr 1
        refine hΘ_0_indep z_ca.1 (setB1_0 b (setOnPair g.j₁ g.j₂ v a)) _ fun l w h hle => ?_
        have hl0 : l = ℓ0 := Fin.ext (by dsimp [ℓ0]; omega)
        subst hl0
        rcases fin2_eq_zero_or_one h with rfl | rfl
        · dsimp only [setB1_0]
          rw [if_neg (fun hc => absurd hc.2 (by decide))]
          have hz_eq : z_ca.1 (ℓ0, w, 0) = b_top (ℓ0, w, 0) :=
            setBulkChoi_fst_of_ne ℓ0 h1' g (b_top, y_top) (c, a) (ℓ0, w, 0)
              (fun e => absurd (Prod.mk.inj (Prod.mk.inj e).2).2 (by decide))
              (fun e => absurd (Prod.mk.inj (Prod.mk.inj e).2).2 (by decide))
              (fun e => hll' (Prod.mk.inj e).1)
              (fun e => hll' (Prod.mk.inj e).1)
          rw [hz_eq, hb_top_agree ℓ0 w 0 (Or.inl (le_refl 0))]
          dsimp only [b_seed, setB1_0]
          have hne : ¬ (ℓ0 = ℓ₁ ∧ (0 : Fin 2) = 0) := fun hc => hll' hc.1
          rw [if_neg hne, if_neg (fun hc => absurd hc.2 (by decide))]
        · dsimp only [setB1_0]
          rw [if_pos ⟨rfl, rfl⟩]
          have h2 := congrFun (setBulkChoi_slice_lower1 ℓ0 h1' g (b_top, y_top) c a) w
          rw [hb_top_v] at h2
          exact h2
      simp_rw [hlhs_term] at hbulk_eq
      rw [hrhs_val] at hbulk_eq
      have hu1 : b_top (ℓ₁, g.j₁, 0) = u g.j₁ := congrFun hb_top_u g.j₁
      have hu2 : b_top (ℓ₁, g.j₂, 0) = u g.j₂ := congrFun hb_top_u g.j₂
      have hv1 : b_top (ℓ0, g.j₁, 1) = v g.j₁ := congrFun hb_top_v g.j₁
      have hv2 : b_top (ℓ0, g.j₂, 1) = v g.j₂ := congrFun hb_top_v g.j₂
      rw [hu1, hu2, hv1, hv2] at hbulk_eq
      have hpull :
          (4⁻¹ : ℂ) * g.U (u g.j₁, u g.j₂) (v g.j₁, v g.j₂) *
            (∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
              star (g.U c a) *
                (abnRawSuffixProd W b_top y_top 0 *
                  F0 b (setOnPair g.j₁ g.j₂ u c) (setOnPair g.j₁ g.j₂ v a))) =
          abnRawSuffixProd W b_top y_top 0 * projGateChoi g (F0 b) u v := by
        unfold projGateChoi
        exact sum16_pull_two _ _ _ _
      rw [hpull] at hbulk_eq
      exact mul_left_cancel₀ hsuf_ne hbulk_eq
    · -- `D = 1`: `ℓ0 = ℓlast`
      let ℓlast : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
      have hℓ_eq : ℓ0 = ℓlast := Fin.ext (by dsimp [ℓ0, ℓlast]; omega)
      have hg_last : g ∈ layers ℓlast := hℓ_eq ▸ hg
      have hfin_eq := hΘ_final g hg_last (setB1_0 b v, u)
      let setF16 : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ABNSystem n D := fun ca =>
        (fun t =>
          if t = (ℓlast, g.j₁, 1) then ca.2.1
          else if t = (ℓlast, g.j₂, 1) then ca.2.2
          else (setB1_0 b v) t,
         setOnPair g.j₁ g.j₂ u ca.1)
      have hchoi16 : (abnFinalChoiProj ℓlast g *ᵥ Θ) (setB1_0 b v, u) =
          (4⁻¹ : ℂ) *
            g.U (u g.j₁, u g.j₂) ((setB1_0 b v) (ℓlast, g.j₁, 1), (setB1_0 b v) (ℓlast, g.j₂, 1)) *
            ∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
              star (g.U c a) * Θ (setF16 (c, a)) := by
        simp only [Matrix.mulVec, dotProduct, abnFinalChoiProj, Matrix.of_apply]
        rw [sum_univ_of_injective_support (g := setF16)]
        · rw [Fintype.sum_prod_type, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
          have hcond : (∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → u w = (setF16 (c, a)).2 w) ∧
              ∀ (l : Fin D) (w : Fin n) (h : Fin 2),
                (l, w, h) ≠ (ℓlast, g.j₁, 1) → (l, w, h) ≠ (ℓlast, g.j₂, 1) →
                (setB1_0 b v) (l, w, h) = (setF16 (c, a)).1 (l, w, h) := by
            refine ⟨fun w e1 e2 => ?_, fun l w h e1 e2 => ?_⟩
            · dsimp [setF16, setOnPair]; simp [e1, e2]
            · dsimp [setF16]; simp [e1, e2]
          rw [if_pos hcond]
          have hn12 : (ℓlast, g.j₂, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
            fun h => g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
          have hc1 : (setF16 (c, a)).2 g.j₁ = c.1 := by simp [setF16, setOnPair]
          have hc2 : (setF16 (c, a)).2 g.j₂ = c.2 := by simp [setF16, setOnPair, g.hne.symm]
          have ha1 : (setF16 (c, a)).1 (ℓlast, g.j₁, 1) = a.1 := by simp [setF16]
          have ha2 : (setF16 (c, a)).1 (ℓlast, g.j₂, 1) = a.2 := by simp [setF16, hn12]
          rw [hc1, hc2, ha1, ha2]; ring
        · rintro ⟨⟨c₁, c₂⟩, ⟨a₁, a₂⟩⟩ ⟨⟨d₁, d₂⟩, ⟨e₁, e₂⟩⟩ heq
          have hc1 := congrFun (congrArg Prod.snd heq) g.j₁
          have hc2 := congrFun (congrArg Prod.snd heq) g.j₂
          have ha1 := congrFun (congrArg Prod.fst heq) (ℓlast, g.j₁, 1)
          have ha2 := congrFun (congrArg Prod.fst heq) (ℓlast, g.j₂, 1)
          have hn12 : (ℓlast, g.j₂, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
            fun h => g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
          simp only [setF16, setOnPair, ↓reduceIte, g.hne.symm, hn12] at hc1 hc2 ha1 ha2
          exact Prod.ext (Prod.ext hc1 hc2) (Prod.ext ha1 ha2)
        · intro z hne
          have hcond : (∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → u w = z.2 w) ∧
              ∀ (l : Fin D) (w : Fin n) (h : Fin 2),
                (l, w, h) ≠ (ℓlast, g.j₁, 1) → (l, w, h) ≠ (ℓlast, g.j₂, 1) →
                (setB1_0 b v) (l, w, h) = z.1 (l, w, h) := by
            by_contra hc; rw [if_neg hc, zero_mul] at hne; exact hne rfl
          refine ⟨((z.2 g.j₁, z.2 g.j₂), (z.1 (ℓlast, g.j₁, 1), z.1 (ℓlast, g.j₂, 1))), ?_⟩
          apply Prod.ext
          · funext t; dsimp [setF16]; split_ifs with e1 e2 <;> [rw [e1]; rw [e2]; exact hcond.2 t.1 t.2.1 t.2.2 e1 e2]
          · funext w; dsimp [setF16, setOnPair]; split_ifs with e1 e2 <;> [rw [e1]; rw [e2]; exact hcond.1 w e1 e2]
      rw [hchoi16] at hfin_eq
      have hv1 : (setB1_0 b v) (ℓlast, g.j₁, 1) = v g.j₁ := by dsimp [setB1_0]; rw [← hℓ_eq]; simp
      have hv2 : (setB1_0 b v) (ℓlast, g.j₂, 1) = v g.j₂ := by dsimp [setB1_0]; rw [← hℓ_eq]; simp
      have hΘ_to_F : ∀ (b' : ABNBulk n D) (y' : ABNOut n), Θ (b', y') = Θ_0 b' y' := by
        intro b' y'
        rw [hΘ_0_eq b' y', abnRawSuffixProd_of_not_lt W b' y' h1, one_mul]
        simp [h1]
      rw [hv1, hv2, hΘ_to_F] at hfin_eq
      have hF_term : ∀ c a : Fin 2 × Fin 2,
          Θ (setF16 (c, a)) = F0 b (setOnPair g.j₁ g.j₂ u c) (setOnPair g.j₁ g.j₂ v a) := by
        intro c a
        change Θ ((setF16 (c, a)).1, (setF16 (c, a)).2) = _
        rw [hΘ_to_F]
        refine hΘ_0_indep _ _ _ fun l w h _ => ?_
        dsimp [setF16, setB1_0, setOnPair]
        by_cases hl : l = ℓ0 ∧ h = 1
        · rcases hl with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, hℓ_eq]
          by_cases hw1 : w = g.j₁
          · subst hw1; simp
          · by_cases hw2 : w = g.j₂
            · subst hw2
              have hn1 : (ℓlast, g.j₂, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
                fun e => g.hne (Prod.mk.inj (Prod.mk.inj e).2).1.symm
              simp [hw1, hn1]
            · have hn1 : (ℓlast, w, (1 : Fin 2)) ≠ (ℓlast, g.j₁, 1) :=
                fun e => hw1 (Prod.mk.inj (Prod.mk.inj e).2).1
              have hn2 : (ℓlast, w, (1 : Fin 2)) ≠ (ℓlast, g.j₂, 1) :=
                fun e => hw2 (Prod.mk.inj (Prod.mk.inj e).2).1
              simp [hw1, hw2, hn1, hn2]
        · have hn1 : (l, w, h) ≠ (ℓlast, g.j₁, 1) := fun e =>
            hl ⟨(Prod.mk.inj e).1.trans hℓ_eq.symm, (Prod.mk.inj (Prod.mk.inj e).2).2⟩
          have hn2 : (l, w, h) ≠ (ℓlast, g.j₂, 1) := fun e =>
            hl ⟨(Prod.mk.inj e).1.trans hℓ_eq.symm, (Prod.mk.inj (Prod.mk.inj e).2).2⟩
          simp [hl, hn1, hn2]
      simp_rw [hF_term] at hfin_eq
      exact hfin_eq
  -- Extract `ζ : ABNOut n → ℂ` depending only on `b (ℓ0, ·, 0)`!
  let mkB0 : ABNOut n → ABNBulk n D := fun x₀ t =>
    if t.1 = ℓ0 ∧ t.2.2 = 0 then x₀ t.2.1 else 0
  let ζ : ABNOut n → ℂ := fun x₀ => avgGateListChoi (layers ℓ0) (F0 (mkB0 x₀)) 0 0
  have hΘ_eq_raw : Θ = abnRawHistoryVec W hD ζ := by
    funext ⟨b, y⟩
    rw [hΘ_0_eq b y]
    set u0 : ABNOut n := if hk1 : 1 < D then fun j => b (⟨1, hk1⟩, j, 0) else y
    have hfac := factor_of_all_projGateChoi (hpart ℓ0) (hF0_choi b) u0 (fun j => b (ℓ0, j, 1))
    have hF0_self : F0 b u0 (fun j => b (ℓ0, j, 1)) = Θ_0 b u0 := by
      dsimp [F0]
      refine hΘ_0_indep _ b u0 fun l w h _ => ?_
      dsimp [setB1_0]
      split_ifs with hc
      · rcases hc with ⟨rfl, rfl⟩; rfl
      · rfl
    have hmk_eq : F0 b = F0 (mkB0 (fun j => b (ℓ0, j, 0))) := by
      funext u v; dsimp [F0]
      refine hΘ_0_indep _ _ u fun l w h hle => ?_
      have hl : l = ℓ0 := Fin.ext (by dsimp [ℓ0]; omega)
      subst hl
      rcases fin2_eq_zero_or_one h with rfl | rfl
      · dsimp only [setB1_0, mkB0]
        rw [if_neg (fun hc => absurd hc.2 (by decide)),
            if_neg (fun hc => absurd hc.2 (by decide)),
            if_pos ⟨rfl, rfl⟩]
      · dsimp only [setB1_0]
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
    rw [← hF0_self, hfac, hmk_eq]
    have hstep0 : abnLayerUnitary (layers ℓ0) u0 (fun j => b (ℓ0, j, 1)) *
        avgGateListChoi (layers ℓ0) (F0 (mkB0 fun j => b (ℓ0, j, 0))) 0 0 =
        abnRawStepHistory W ζ 0 hD b u0 := rfl
    rw [hstep0]
    exact abnRawSuffixProd_mul_rawStepHistory W hD ζ b y 0 hD
  -- Show `ABNInitValid a ζ`
  have hζ_valid : ABNInitValid a ζ := by
    intro x₀ ⟨j, hj, hxj⟩
    have hxj1 : x₀ j = 1 := by
      rcases fin2_eq_zero_or_one (x₀ j) with h0' | h1'
      · exact absurd h0' hxj
      · exact h1'
    obtain ⟨b_top, y_top, hb_agree, hsuf_ne⟩ := exists_abnRawSuffixProd_ne_zero hW 0 (mkB0 x₀)
    have hW0h : (W ℓ0)ᴴ ∈ Matrix.unitaryGroup (ABNOut n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp (hW ℓ0)
    obtain ⟨v0, hv0_ne⟩ := exists_ne_zero_entry_of_unitary hW0h
      (if hk1 : 1 < D then fun j' => b_top (⟨1, hk1⟩, j', 0) else y_top)
    have hW0_ne : W ℓ0 (if hk1 : 1 < D then fun j' => b_top (⟨1, hk1⟩, j', 0) else y_top) v0 ≠ 0 := by
      intro hc; apply hv0_ne; simp [Matrix.conjTranspose_apply, hc]
    let b_test : ABNBulk n D := fun t =>
      if t.1 = ℓ0 ∧ t.2.2 = 1 then v0 t.2.1 else b_top t
    have hbj1 : b_test (ℓ0, j, 0) = 1 := by
      dsimp only [b_test]
      have hne : ¬ (ℓ0 = ℓ0 ∧ (0 : Fin 2) = 1) := fun hc => absurd hc.2 (by decide)
      rw [if_neg hne, hb_agree ℓ0 j 0 (Or.inl (le_refl 0))]
      simp [mkB0, hxj1]
    have hzero := hΘ_in j hj (b_test, y_top) hbj1
    rw [hΘ_eq_raw, ← abnRawSuffixProd_mul_rawStepHistory W hD ζ b_test y_top 0 hD] at hzero
    have hsuf_eq : abnRawSuffixProd W b_test y_top 0 = abnRawSuffixProd W b_top y_top 0 := by
      refine abnRawSuffixProd_congr W 0 rfl fun l w h hcond => ?_
      dsimp only [b_test]
      have hne : ¬ (l = ℓ0 ∧ h = 1) := by
        rintro ⟨rfl, _⟩; dsimp [ℓ0] at hcond; rcases hcond with h1 | ⟨h2, _⟩ <;> omega
      rw [if_neg hne]
    have hu_eq : (if hk1 : 1 < D then fun j' => b_test (⟨1, hk1⟩, j', 0) else y_top) =
        (if hk1 : 1 < D then fun j' => b_top (⟨1, hk1⟩, j', 0) else y_top) := by
      split_ifs with hk1
      · funext j'; dsimp only [b_test]
        have hne : ¬ ((⟨1, hk1⟩ : Fin D) = ℓ0 ∧ (0 : Fin 2) = 1) :=
          fun hc => absurd hc.2 (by decide)
        rw [if_neg hne]
      · rfl
    have hv_eq : (fun j' => b_test (ℓ0, j', 1)) = v0 := by
      funext j'; dsimp only [b_test]; rw [if_pos ⟨rfl, rfl⟩]
    have hb0_eq : (fun j' => b_test (ℓ0, j', 0)) = x₀ := by
      funext j'; dsimp only [b_test]
      have hne : ¬ (ℓ0 = ℓ0 ∧ (0 : Fin 2) = 1) := fun hc => absurd hc.2 (by decide)
      rw [if_neg hne, hb_agree ℓ0 j' 0 (Or.inl (le_refl 0))]
      simp [mkB0]
    dsimp only [abnRawStepHistory] at hzero
    change abnRawSuffixProd W b_test y_top 0 *
        (W ℓ0 (if hk1 : 1 < D then fun j' => b_test (⟨1, hk1⟩, j', 0) else y_top)
              (fun j' => b_test (ℓ0, j', 1)) *
          ζ (fun j' => b_test (ℓ0, j', 0))) = 0 at hzero
    rw [hsuf_eq, hu_eq, hv_eq, hb0_eq, ← mul_assoc] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hsuf_ne hW0_ne)
  -- Rescale `ζ` by `c_univ⁻¹` (`c_univ ≠ 0` since `0 < δ`) and cancel `abnLambdaUniv δ`!
  let c_univ : ℂ :=
    ((((Real.sqrt (1 + 3 * δ ^ 2))⁻¹) ^ (D * n) * δ ^ (D * n) : ℝ) : ℂ) *
      (((Real.sqrt 2 : ℝ) : ℂ) ^ (D * n))
  have hc_ne : c_univ ≠ 0 := by
    dsimp [c_univ]
    have h1 : 0 < ((Real.sqrt (1 + 3 * δ ^ 2))⁻¹) ^ (D * n) * δ ^ (D * n) := by positivity
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne')
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h2.ne'))
  let ξ : ABNOut n → ℂ := c_univ⁻¹ • ζ
  have hξ_valid : ABNInitValid a ξ := by
    intro x₀ hx
    simp only [ξ, Pi.smul_apply, hζ_valid x₀ hx, smul_zero]
  refine ⟨ξ, hξ_valid, ?_⟩
  have hdiff_zero : abnLambdaUniv δ *ᵥ (Φ - abnPEPSVec layers δ ξ) = 0 := by
    rw [Matrix.mulVec_sub]
    change Θ - abnLambdaUniv δ *ᵥ abnCustomPEPSVec W δ ξ = 0
    rw [hΘ_eq_raw, abnLambdaUniv_mulVec_abnCustomPEPSVec hD W δ ξ]
    have hlin : abnRawHistoryVec W hD (c_univ⁻¹ • ζ) = c_univ⁻¹ • abnRawHistoryVec W hD ζ := by
      have hstep_smul : ∀ (k : ℕ) (hk : k + 1 ≤ D) (b : ABNBulk n D) (z : ABNOut n),
          abnRawStepHistory W (c_univ⁻¹ • ζ) k hk b z =
            c_univ⁻¹ * abnRawStepHistory W ζ k hk b z := by
        intro k
        induction k with
        | zero =>
            intro hk b z; unfold abnRawStepHistory
            simp only [Pi.smul_apply, smul_eq_mul]; ring
        | succ k' ih =>
            intro hk b z; unfold abnRawStepHistory
            rw [ih (Nat.le_of_succ_le hk)]; ring
      funext ⟨b, y⟩
      unfold abnRawHistoryVec
      rw [hstep_smul]; rfl
    rw [hlin, smul_smul, mul_inv_cancel₀ hc_ne, one_smul, sub_self]
  have heq_sub := (abnLambdaList_mulVec_eq_zero_iff hδ.ne'
    (Finset.univ : Finset (Fin D × Fin n)).toList (Φ - abnPEPSVec layers δ ξ)).mp hdiff_zero
  exact sub_eq_zero.mp heq_sub

/-- Kernel equivalence and nonnegativity of `abnRescaledHParent`:
`0 ≤ expVal (abnRescaledHParent ...) Φ`, and
`expVal (abnRescaledHParent ...) Φ = 0 → expVal (abnHParent hD a layers δ) Φ = 0`. -/
theorem abnRescaledHParent_nonneg_and_ker {n D : ℕ} (hD : 0 < D) (a : ℕ)
    (layers : Fin D → List (ABNTwoQubitGate n)) (δ : ℝ)
    (hInResc : Fin n → ABNMat n D)
    (hGateResc : Fin D → ABNTwoQubitGate n → ABNMat n D)
    (hIn : ∀ j : Fin n, j.1 < a → IsKernelNormOneRescaled (abnSingleInTerm hD j δ) (hInResc j))
    (hGate : ∀ (ℓ : Fin D) (g : ABNTwoQubitGate n),
      g ∈ layers ℓ → IsKernelNormOneRescaled (abnGatePropTerm ℓ g δ) (hGateResc ℓ g)) :
    (∀ Φ : ABNVec n D, 0 ≤ expVal (abnRescaledHParent a layers hInResc hGateResc) Φ) ∧
    (∀ Φ : ABNVec n D,
      expVal (abnRescaledHParent a layers hInResc hGateResc) Φ = 0 →
      expVal (abnHParent hD a layers δ) Φ = 0) := by
  have hIn_nn : ∀ (Φ : ABNVec n D) (j : Fin n),
      0 ≤ expVal (if j.1 < a then hInResc j else 0) Φ := by
    intro Φ j; split_ifs with hj
    · exact ((hIn j hj).2.1 Φ).1
    · simp [expVal]
  have hLayer_nn : ∀ (Φ : ABNVec n D) (ℓ : Fin D),
      0 ≤ expVal (((layers ℓ).map fun g => hGateResc ℓ g).sum) Φ := by
    intro Φ ℓ
    rw [expVal_list_sum, List.map_map]
    have hlist : ∀ (G : List (ABNTwoQubitGate n)),
        (∀ g ∈ G, 0 ≤ expVal (hGateResc ℓ g) Φ) →
        0 ≤ (G.map ((fun M => expVal M Φ) ∘ fun g => hGateResc ℓ g)).sum := by
      intro G
      induction G with
      | nil => intro _; simp
      | cons g Gs ih =>
          intro hG; simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          linarith [hG g List.mem_cons_self, ih (fun g' hg' => hG g' (List.mem_cons_of_mem g hg'))]
    exact hlist (layers ℓ) (fun g hg => ((hGate ℓ g hg).2.1 Φ).1)
  have hsplit : ∀ Φ : ABNVec n D,
      expVal (abnRescaledHParent a layers hInResc hGateResc) Φ =
        (∑ j : Fin n, expVal (if j.1 < a then hInResc j else 0) Φ) +
        (∑ ℓ : Fin D, expVal (((layers ℓ).map fun g => hGateResc ℓ g).sum) Φ) := by
    intro Φ; unfold abnRescaledHParent
    rw [expVal_add, expVal_sum, expVal_sum]
  refine ⟨fun Φ => ?_, fun Φ h0 => ?_⟩
  · rw [hsplit Φ]
    exact add_nonneg (Finset.sum_nonneg fun j _ => hIn_nn Φ j)
      (Finset.sum_nonneg fun ℓ _ => hLayer_nn Φ ℓ)
  · rw [hsplit Φ] at h0
    have hs1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hIn_nn Φ j
    have hs2 := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.univ) => hLayer_nn Φ ℓ
    have hIn_z : ∀ j : Fin n, j.1 < a → abnSingleInTerm hD j δ *ᵥ Φ = 0 := by
      intro j hj
      have hj_le := Finset.single_le_sum (fun j' _ => hIn_nn Φ j') (Finset.mem_univ j)
      have hj_exp : expVal (hInResc j) Φ = 0 := by
        have h1 : expVal (if j.1 < a then hInResc j else 0) Φ ≤ 0 := by linarith
        rw [if_pos hj] at h1
        exact le_antisymm h1 (((hIn j hj).2.1 Φ).1)
      have hresc0 := mulVec_eq_zero_of_hermitian_psd_expVal_zero
        (hIn j hj).1 (fun ψ => ((hIn j hj).2.1 ψ).1) hj_exp
      exact ((hIn j hj).2.2 Φ).mpr hresc0
    have hGate_z : ∀ (ℓ : Fin D) (g : ABNTwoQubitGate n),
        g ∈ layers ℓ → abnGatePropTerm ℓ g δ *ᵥ Φ = 0 := by
      intro ℓ g hg
      have hℓ_le := Finset.single_le_sum (fun ℓ' _ => hLayer_nn Φ ℓ') (Finset.mem_univ ℓ)
      have hℓ_exp : expVal (((layers ℓ).map fun g' => hGateResc ℓ g').sum) Φ = 0 := by
        linarith [hLayer_nn Φ ℓ]
      rw [expVal_list_sum, List.map_map] at hℓ_exp
      have hlist_le : ∀ (G : List (ABNTwoQubitGate n)),
          (∀ g' ∈ G, 0 ≤ expVal (hGateResc ℓ g') Φ) → g ∈ G →
          expVal (hGateResc ℓ g) Φ ≤
            (G.map ((fun M => expVal M Φ) ∘ fun g' => hGateResc ℓ g')).sum :=
        fun G hG hm => list_le_sum_of_mem_nonneg
          ((fun M => expVal M Φ) ∘ fun g' => hGateResc ℓ g') G hG hm
      have hg_exp : expVal (hGateResc ℓ g) Φ = 0 :=
        le_antisymm
          ((hlist_le (layers ℓ) (fun g' hg' => ((hGate ℓ g' hg').2.1 Φ).1) hg).trans hℓ_exp.le)
          (((hGate ℓ g hg).2.1 Φ).1)
      have hresc0 := mulVec_eq_zero_of_hermitian_psd_expVal_zero
        (hGate ℓ g hg).1 (fun ψ => ((hGate ℓ g hg).2.1 ψ).1) hg_exp
      exact ((hGate ℓ g hg).2.2 Φ).mpr hresc0
    unfold abnHParent abnHIn abnSingleInTerm at *
    rw [expVal_add, expVal_sum, expVal_sum]
    have hs1_z : (∑ j : Fin n, expVal (if j.1 < a then
        let P1 : ABNMat n D := Matrix.diagonal fun x => if x.1 (⟨0, hD⟩, j, 0) = 1 then 1 else 0
        abnLambda ⟨0, hD⟩ j δ * P1 * abnLambda ⟨0, hD⟩ j δ else 0) Φ) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · unfold expVal; rw [hIn_z j hj, dotProduct_zero, Complex.zero_re]
      · simp [expVal]
    have hs2_z : (∑ ℓ : Fin D, expVal (((layers ℓ).map fun g => abnGatePropTerm ℓ g δ).sum) Φ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      rw [expVal_list_sum, List.map_map]
      have hlist_z : ∀ (G : List (ABNTwoQubitGate n)),
          (∀ g ∈ G, abnGatePropTerm ℓ g δ *ᵥ Φ = 0) →
          (G.map ((fun M => expVal M Φ) ∘ fun g => abnGatePropTerm ℓ g δ)).sum = 0 := by
        intro G
        induction G with
        | nil => intro _; simp
        | cons g Gs ih =>
            intro hG; simp only [List.map_cons, List.sum_cons, Function.comp_apply]
            have hz : expVal (abnGatePropTerm ℓ g δ) Φ = 0 := by
              unfold expVal; rw [hG g List.mem_cons_self, dotProduct_zero, Complex.zero_re]
            rw [hz, ih (fun g' hg' => hG g' (List.mem_cons_of_mem g hg')), add_zero]
      exact hlist_z (layers ℓ) (hGate_z ℓ)
    rw [hs1_z, hs2_z, add_zero]

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

