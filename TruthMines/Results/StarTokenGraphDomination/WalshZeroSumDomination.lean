module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.StarTokenGraphDomination.Basic

@[expose] public section

/-!
# Sub-Half Domination Upper Bound `505 / 1024 < 1 / 2` for `5`-Token Graphs of Stars

For `k = 5`, determining the asymptotic domination density of the `5`-token graph
`F_5(S_n) ≅ B(n; 4, 5) = G_{5, 4}` is the first open higher-order case of Problem 1 in
Section 4 of Kalinowski and Leck (*Discrete Applied Mathematics* **357**, 2024, 161–172;
`arXiv:2311.05327v2`) and Section 4.5 / Conjecture 7.3 of Acosta Troncoso, Hernández-Cruz,
and Trujillo-Negrete (*Token graphs of stars*, `arXiv:2611.11191v1`, 2026), following `k = 3`
(settled at `3 / 4` by Kalinowski–Leck 2024, Theorem 1) and `k = 4` (not addressed here;
upper bound `17 / 27` in `arXiv:2611.11191v1`, Theorem 4.11, matching the lower bound only
conditionally on Turán's conjecture `π_4 = 5 / 9`).

Prior upper bounds on `γ(F_5(S_n)) / C(n, 4)` as `n → ∞` were:
* `101 / 128 = 0.7890625` (Acosta Troncoso–Hernández-Cruz–Trujillo-Negrete 2026, Theorem 4.5);
* `≈ 0.68232` (Kalinowski–Leck 2024, Theorem 3 at `r = 4`);
* `5 / 8 = 0.62500` (Fabila-Monroy and Gómez-Galicia, `arXiv:2509.16448v1`, Theorem 3.2);
* `5 / 16 + 1 / 5 = 41 / 80 = 0.51250` from combining the best-known hypergraph Turán upper
  bound `t(5, 4) ≤ 5 / 16` (Giraud, *C. R. Acad. Sci. Paris Sér. A–B* **289**, 1979, A85–A87;
  Sidorenko, *J. Combin. Theory Ser. A* **77**, 1997, 134–147, Eq. (4); confirmed as current
  best-known in Gao, Kuang, Pikhurko, and Wang, `arXiv:2608.23967v1`, Section 1) with an
  independent modulo-`n` zero-sum `5`-set cover of density `1 / 5`.

This module couples zero-sum hypergraph templates directly to the `32`-part (`t = 4`, `16 + 16`)
Walsh–Hadamard realization of Giraud's `K_5^{(4)}`-free `4`-graph. Using an
`AGL_1(𝔽_{16})`-equivariant template decomposition (`63` orbits, `9,732` zero-sum templates)
verified in the Lean 4 kernel via `decide` with default `maxHeartbeats` and `maxRecDepth`, we
prove:

1. **Exact all-`n` polynomial bound** (`dominationNumber_tokenGraph_star_5_add_le`,
   `dominationNumber_tokenGraph_star_5_le`, and standalone pure-Mathlib
   `exists_star_5_token_dominating_finset_le`): for every `n : ℕ` with `q = n / 32`,
   `γ(F_5(S_n)) + 816 C(q, 4) + 720 q C(q, 3) + 360 C(q, 2)^2 + 10800 q^2 C(q, 2) + 16500 q^4 ≤ C(n, 4)`.
2. **Improved asymptotic bound** (`eventually_dominationNumber_tokenGraph_star_5_le`):
   `γ(F_5(S_n)) ≤ (505 / 1024 + ε) C(n, 4)` for all sufficiently large `n`, where
   `505 / 1024 = 0.4931640625 < 1 / 2 < 41 / 80 = 0.5125`.
3. **Strict sub-half domination density** (`two_mul_dominationNumber_tokenGraph_star_5_lt_of_ge`,
   `eventually_two_mul_dominationNumber_tokenGraph_star_5_lt`, and standalone pure-Mathlib
   `eventually_exists_star_5_token_dominating_finset_lt_half`):
   `2 * γ(F_5(S_n)) < C(n, 4)` for every `n ≥ 9859`.
-/

set_option autoImplicit false

namespace TruthMines.Results.StarTokenGraphDomination

section GridZeroSumTemplates

/-- Embedding `b ↦ (a, b)` into a product type. -/
def pairRightEmbedding {α β : Type*} (a : α) : β ↪ α × β where
  toFun b := (a, b)
  inj' _ _ h := (Prod.mk.inj h).2

@[simp] lemma pairRightEmbedding_apply {α β : Type*} (a : α) (b : β) :
    pairRightEmbedding a b = (a, b) := rfl

/-- Fiber of `A ⊆ Fin m × Fin q` over part `i : Fin m`. -/
def partFiber {m q : ℕ} (A : Finset (Fin m × Fin q)) (i : Fin m) : Finset (Fin q) :=
  Finset.univ.filter (fun x => (i, x) ∈ A)

@[simp] lemma mem_partFiber {m q : ℕ} {A : Finset (Fin m × Fin q)} {i : Fin m} {x : Fin q} :
    x ∈ partFiber A i ↔ (i, x) ∈ A := by
  simp [partFiber]

/-- Occupation vector `(|A ∩ V_0|, …, |A ∩ V_{m-1}|)` of `A ⊆ Fin m × Fin q`. -/
def occVec {m q : ℕ} (A : Finset (Fin m × Fin q)) : Fin m → ℕ :=
  fun i => (partFiber A i).card

/-- Sum of second-coordinate values of `A ⊆ Fin m × Fin q`. -/
def coordSum {m q : ℕ} (A : Finset (Fin m × Fin q)) : ℕ :=
  ∑ p ∈ A, p.2.1

lemma card_eq_sum_occVec {m q : ℕ} (A : Finset (Fin m × Fin q)) :
    A.card = ∑ i : Fin m, occVec A i := by
  let partSlice : Fin m → Finset (Fin m × Fin q) :=
    fun i => (partFiber A i).map (pairRightEmbedding i)
  have hdisj : ∀ i₁ ∈ (Finset.univ : Finset (Fin m)),
      ∀ i₂ ∈ (Finset.univ : Finset (Fin m)), i₁ ≠ i₂ →
      Disjoint (partSlice i₁) (partSlice i₂) := by
    intro i₁ _ i₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨x₁, -, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨x₂, -, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  have hEq : Finset.univ.biUnion partSlice = A := by
    ext ⟨i, x⟩
    simp [partSlice]
  calc A.card
      = (Finset.univ.biUnion partSlice).card := by rw [hEq]
    _ = ∑ i : Fin m, (partSlice i).card := Finset.card_biUnion hdisj
    _ = ∑ i : Fin m, occVec A i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [partSlice, occVec]

lemma partFiber_insert_eq {m q : ℕ} (e : Finset (Fin m × Fin q))
    (j : Fin m) (y : Fin q) :
    partFiber (insert (j, y) e) j = insert y (partFiber e j) := by
  ext x
  simp [partFiber]

lemma partFiber_insert_ne {m q : ℕ} (e : Finset (Fin m × Fin q))
    {j i : Fin m} (y : Fin q) (hij : i ≠ j) :
    partFiber (insert (j, y) e) i = partFiber e i := by
  ext x
  simp [partFiber, hij]

lemma partFiber_erase_eq {m q : ℕ} (A : Finset (Fin m × Fin q))
    (j : Fin m) (y : Fin q) :
    partFiber (A.erase (j, y)) j = (partFiber A j).erase y := by
  ext x
  simp only [mem_partFiber, Finset.mem_erase]
  exact ⟨fun ⟨hne, hmem⟩ => ⟨fun hxy => hne (congrArg (Prod.mk j) hxy), hmem⟩,
    fun ⟨hxy, hmem⟩ => ⟨fun h => hxy (Prod.mk.inj h).2, hmem⟩⟩

lemma partFiber_erase_ne {m q : ℕ} (A : Finset (Fin m × Fin q))
    {j i : Fin m} (y : Fin q) (hij : i ≠ j) :
    partFiber (A.erase (j, y)) i = partFiber A i := by
  ext x
  simp [partFiber, hij]

lemma occVec_insert_of_notMem {m q : ℕ} {e : Finset (Fin m × Fin q)}
    {j : Fin m} {y : Fin q} (hnot : (j, y) ∉ e) :
    occVec (insert (j, y) e) = Function.update (occVec e) j (occVec e j + 1) := by
  ext i
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    dsimp [occVec]
    rw [partFiber_insert_eq, Finset.card_insert_of_notMem (by simpa using hnot)]
  · rw [Function.update_of_ne hij]
    dsimp [occVec]
    rw [partFiber_insert_ne e y hij]

lemma occVec_erase_of_mem {m q : ℕ} {A : Finset (Fin m × Fin q)}
    {j : Fin m} {y : Fin q} (hmem : (j, y) ∈ A) :
    occVec (A.erase (j, y)) = Function.update (occVec A) j (occVec A j - 1) := by
  ext i
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    dsimp [occVec]
    rw [partFiber_erase_eq, Finset.card_erase_of_mem (by simpa using hmem)]
  · rw [Function.update_of_ne hij]
    dsimp [occVec]
    rw [partFiber_erase_ne A y hij]

/-- Zero-sum subsets of `Fin m × Fin q` having exact occupation vector `t`. -/
def templateSet {m : ℕ} (q : ℕ) (t : Fin m → ℕ) :
    Finset (Finset (Fin m × Fin q)) :=
  (Finset.univ : Finset (Fin m × Fin q)).powerset.filter
    (fun A => occVec A = t ∧ coordSum A % q = 0)

/-- Unique residue in `Fin q` completing `s` to `0 mod q` (`1 ≤ q`). -/
def complResidue {q : ℕ} (hq : 1 ≤ q) (s : ℕ) : Fin q :=
  ⟨(q - s % q) % q, Nat.mod_lt _ (by omega)⟩

lemma add_complResidue_mod_eq_zero {q : ℕ} (hq : 1 ≤ q) (s : ℕ) :
    ((complResidue hq s).1 + s) % q = 0 := by
  dsimp [complResidue]
  have hlt : s % q < q := Nat.mod_lt s (by omega)
  by_cases h0 : s % q = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, zero_add, h0]
  · have hlt2 : q - s % q < q := by omega
    rw [Nat.mod_eq_of_lt hlt2, ← Nat.add_mod_mod, Nat.sub_add_cancel (Nat.le_of_lt hlt),
      Nat.mod_self]

lemma complResidue_unique {q : ℕ} (hq : 1 ≤ q) {s : ℕ} (y : Fin q)
    (hy : (y.1 + s) % q = 0) :
    y = complResidue hq s := by
  apply Fin.ext
  dsimp [complResidue]
  have hy_lt : y.1 < q := y.2
  have hs_lt : s % q < q := Nat.mod_lt s (by omega)
  have hmod : (y.1 + s % q) % q = 0 := by rwa [Nat.add_mod_mod]
  by_cases h0 : s % q = 0
  · rw [h0, add_zero, Nat.mod_eq_of_lt hy_lt] at hmod
    rw [h0, Nat.sub_zero, Nat.mod_self, hmod]
  · have hsum_lt : y.1 + s % q < 2 * q := by omega
    have hsum_pos : 0 < y.1 + s % q := by omega
    have hsum_eq : y.1 + s % q = q := by
      rcases Nat.dvd_of_mod_eq_zero hmod with ⟨c, hc⟩
      have hc1 : c = 1 := by nlinarith
      subst hc1; omega
    have hsub_lt : q - s % q < q := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    omega

/-- Exact cardinality of `templateSet q t` when `t i₀ = 1` and `1 ≤ q`. -/
theorem card_templateSet {m q : ℕ} (hq : 1 ≤ q) (t : Fin m → ℕ) (i₀ : Fin m)
    (hti₀ : t i₀ = 1) :
    (templateSet q t).card =
      ∏ i ∈ Finset.univ.erase i₀, Nat.choose q (t i) := by
  let S_idx : Fin m → Finset (Finset (Fin q)) :=
    fun i => (Finset.univ : Finset (Fin q)).powersetCard (t i)
  let PiSet := (Finset.univ.erase i₀).pi S_idx
  have hPi_card : PiSet.card = ∏ i ∈ Finset.univ.erase i₀, Nat.choose q (t i) := by
    dsimp [PiSet, S_idx]
    rw [Finset.card_pi]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hPi_card]
  let toPi : ∀ A ∈ templateSet q t, ∀ i ∈ Finset.univ.erase i₀, Finset (Fin q) :=
    fun A _ i _ => partFiber A i
  have htoPi_mem : ∀ A (hA : A ∈ templateSet q t), toPi A hA ∈ PiSet := by
    intro A hA
    rcases (Finset.mem_filter.mp hA).2 with ⟨hocc, -⟩
    refine Finset.mem_pi.mpr (fun i _ => ?_)
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    exact congrFun hocc i
  let liftSlice (i : Fin m) (F : Finset (Fin q)) : Finset (Fin m × Fin q) :=
    F.map (pairRightEmbedding i)
  refine Finset.card_bij toPi htoPi_mem ?_ ?_
  · intro A₁ hA₁ A₂ hA₂ hEqPi
    rcases (Finset.mem_filter.mp hA₁).2 with ⟨hocc₁, hmod₁⟩
    rcases (Finset.mem_filter.mp hA₂).2 with ⟨hocc₂, hmod₂⟩
    have hfib_ne : ∀ i : Fin m, i ≠ i₀ → partFiber A₁ i = partFiber A₂ i := by
      intro i hi
      have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      exact congrFun (congrFun hEqPi i) hmem
    have hc1 : (partFiber A₁ i₀).card = 1 := by rw [← hti₀]; exact congrFun hocc₁ i₀
    have hc2 : (partFiber A₂ i₀).card = 1 := by rw [← hti₀]; exact congrFun hocc₂ i₀
    rcases Finset.card_eq_one.mp hc1 with ⟨y₁, hy₁Eq⟩
    rcases Finset.card_eq_one.mp hc2 with ⟨y₂, hy₂Eq⟩
    have hy₁A : (i₀, y₁) ∈ A₁ := by
      rw [← mem_partFiber, hy₁Eq]; exact Finset.mem_singleton_self y₁
    have hy₂A : (i₀, y₂) ∈ A₂ := by
      rw [← mem_partFiber, hy₂Eq]; exact Finset.mem_singleton_self y₂
    have hA₁_er_eq : A₁.erase (i₀, y₁) = A₂.erase (i₀, y₂) := by
      ext ⟨i, x⟩
      by_cases hi : i = i₀
      · subst hi
        rw [← mem_partFiber, ← mem_partFiber, partFiber_erase_eq, partFiber_erase_eq,
          hy₁Eq, hy₂Eq]
        simp
      · rw [← mem_partFiber, ← mem_partFiber, partFiber_erase_ne _ _ hi,
          partFiber_erase_ne _ _ hi, hfib_ne i hi]
    have hsum1 : (y₁.1 + coordSum (A₁.erase (i₀, y₁))) % q = 0 := by
      have hsplit : coordSum A₁ = y₁.1 + coordSum (A₁.erase (i₀, y₁)) := by
        dsimp [coordSum]
        rw [← Finset.add_sum_erase A₁ (fun p => p.2.1) hy₁A]
      rwa [← hsplit]
    have hsum2 : (y₂.1 + coordSum (A₁.erase (i₀, y₁))) % q = 0 := by
      rw [hA₁_er_eq]
      have hsplit : coordSum A₂ = y₂.1 + coordSum (A₂.erase (i₀, y₂)) := by
        dsimp [coordSum]
        rw [← Finset.add_sum_erase A₂ (fun p => p.2.1) hy₂A]
      rwa [← hsplit]
    have hy_eq : y₁ = y₂ :=
      (complResidue_unique hq y₁ hsum1).trans (complResidue_unique hq y₂ hsum2).symm
    subst hy_eq
    calc A₁ = insert (i₀, y₁) (A₁.erase (i₀, y₁)) := (Finset.insert_erase hy₁A).symm
      _ = insert (i₀, y₁) (A₂.erase (i₀, y₁)) := by rw [hA₁_er_eq]
      _ = A₂ := Finset.insert_erase hy₂A
  · intro f hf
    let base : Finset (Fin m × Fin q) :=
      (Finset.univ.erase i₀).attach.biUnion (fun i => liftSlice i.1 (f i.1 i.2))
    let y₀ : Fin q := complResidue hq (coordSum base)
    let A : Finset (Fin m × Fin q) := insert (i₀, y₀) base
    have hy₀_not_base : (i₀, y₀) ∉ base := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨⟨i, hi⟩, -, hslice⟩
      rcases Finset.mem_map.mp hslice with ⟨x, -, hEq⟩
      exact (Finset.mem_erase.mp hi).1 (Prod.mk.inj hEq).1
    have hfib_base_ne : ∀ i (hi : i ∈ Finset.univ.erase i₀),
        partFiber base i = f i hi := by
      intro i hi
      ext x
      simp only [mem_partFiber, base, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists, liftSlice, Finset.mem_map, pairRightEmbedding_apply]
      constructor
      · rintro ⟨i', hi', x', hx', hEq⟩
        cases (Prod.mk.inj hEq).1
        cases (Prod.mk.inj hEq).2
        exact hx'
      · intro hx
        exact ⟨i, hi, x, hx, rfl⟩
    have hfib_base_i₀ : partFiber base i₀ = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      rw [mem_partFiber] at hx
      rcases Finset.mem_biUnion.mp hx with ⟨⟨i, hi⟩, -, hslice⟩
      rcases Finset.mem_map.mp hslice with ⟨x', -, hEq⟩
      exact (Finset.mem_erase.mp hi).1 (Prod.mk.inj hEq).1
    have hA_fib_ne : ∀ i (hi : i ∈ Finset.univ.erase i₀),
        partFiber A i = f i hi := by
      intro i hi
      dsimp [A]
      rw [partFiber_insert_ne base y₀ (Finset.mem_erase.mp hi).1]
      exact hfib_base_ne i hi
    have hA_occ : occVec A = t := by
      ext i
      by_cases hi : i = i₀
      · subst hi
        dsimp [occVec, A]
        rw [partFiber_insert_eq, hfib_base_i₀, hti₀]
        rfl
      · have hmem : i ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        dsimp [occVec]
        rw [hA_fib_ne i hmem]
        exact (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i hmem)).2
    have hA_mod : coordSum A % q = 0 := by
      dsimp [A, coordSum]
      rw [Finset.sum_insert hy₀_not_base]
      exact add_complResidue_mod_eq_zero hq (coordSum base)
    have hA_mem : A ∈ templateSet q t :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), hA_occ, hA_mod⟩
    refine ⟨A, hA_mem, ?_⟩
    ext i hi x
    change x ∈ partFiber A i ↔ x ∈ f i hi
    rw [hA_fib_ne i hi]

/-- Occupation vector obtained by decrementing coordinate `j` by `1`. -/
def faceVec {m : ℕ} (t : Fin m → ℕ) (j : Fin m) : Fin m → ℕ :=
  Function.update t j (t j - 1)

/-- Subsets of `Fin m × Fin q` of occupation `faceVec t j` covered by `templateSet q t`. -/
def coveredFaceSetAt {m q : ℕ} (hq : 1 ≤ q) (t : Fin m → ℕ) (j : Fin m) :
    Finset (Finset (Fin m × Fin q)) :=
  (Finset.univ : Finset (Fin m × Fin q)).powerset.filter
    (fun e => occVec e = faceVec t j ∧ (j, complResidue hq (coordSum e)) ∉ e)

lemma mem_templateSet_insert_complResidue {m q : ℕ} (hq : 1 ≤ q)
    {t : Fin m → ℕ} {j : Fin m} (htj : 1 ≤ t j)
    {e : Finset (Fin m × Fin q)} (he : e ∈ coveredFaceSetAt hq t j) :
    insert (j, complResidue hq (coordSum e)) e ∈ templateSet q t ∧
      e ⊆ insert (j, complResidue hq (coordSum e)) e := by
  rcases (Finset.mem_filter.mp he).2 with ⟨hocc, hnot⟩
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩,
    Finset.subset_insert _ _⟩
  · rw [occVec_insert_of_notMem hnot, hocc]
    ext i
    by_cases hij : i = j
    · subst hij
      simp only [faceVec, Function.update_self]
      omega
    · simp [faceVec, hij]
  · change (∑ p ∈ insert (j, complResidue hq (coordSum e)) e, p.2.1) % q = 0
    rw [Finset.sum_insert hnot]
    exact add_complResidue_mod_eq_zero hq (coordSum e)

/-- Exact cardinality of `coveredFaceSetAt hq t j`. -/
theorem card_coveredFaceSetAt {m q : ℕ} (hq : 1 ≤ q)
    (t : Fin m → ℕ) (j : Fin m) (htj : 1 ≤ t j) :
    (coveredFaceSetAt hq t j).card = t j * (templateSet q t).card := by
  let Pairs : Finset (Finset (Fin m × Fin q) × Fin q) :=
    (templateSet q t).biUnion (fun A =>
      (partFiber A j).map (pairRightEmbedding A))
  have hPairs_card : Pairs.card = t j * (templateSet q t).card := by
    have hdisj : ∀ A₁ ∈ templateSet q t, ∀ A₂ ∈ templateSet q t, A₁ ≠ A₂ →
        Disjoint
          ((partFiber A₁ j).map (pairRightEmbedding A₁))
          ((partFiber A₂ j).map (pairRightEmbedding A₂)) := by
      intro A₁ _ A₂ _ hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.mp hp1 with ⟨y₁, -, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨y₂, -, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
    dsimp [Pairs]
    rw [Finset.card_biUnion hdisj]
    have hpoint : ∀ A ∈ templateSet q t,
        ((partFiber A j).map (pairRightEmbedding A)).card = t j := by
      intro A hA
      rw [Finset.card_map]
      exact congrFun (Finset.mem_filter.mp hA).2.1 j
    rw [Finset.sum_congr rfl hpoint, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hPairs_card]
  refine Finset.card_bij'
    (fun e _ => (insert (j, complResidue hq (coordSum e)) e, complResidue hq (coordSum e)))
    (fun p _ => p.1.erase (j, p.2))
    ?_ ?_ ?_ ?_
  · intro e he
    have hins := (mem_templateSet_insert_complResidue hq htj he).1
    refine Finset.mem_biUnion.mpr ⟨insert (j, complResidue hq (coordSum e)) e, hins, ?_⟩
    refine Finset.mem_map.mpr ⟨complResidue hq (coordSum e), ?_, rfl⟩
    rw [mem_partFiber]
    exact Finset.mem_insert_self _ _
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨A, hA, hpMap⟩
    rcases Finset.mem_map.mp hpMap with ⟨y, hyFib, hpEq⟩
    rw [pairRightEmbedding_apply] at hpEq
    subst hpEq
    have hjyA : (j, y) ∈ A := mem_partFiber.mp hyFib
    rcases (Finset.mem_filter.mp hA).2 with ⟨hoccA, hmodA⟩
    have her_occ : occVec (A.erase (j, y)) = faceVec t j := by
      rw [occVec_erase_of_mem hjyA, hoccA]
      rfl
    have hy_compl : y = complResidue hq (coordSum (A.erase (j, y))) := by
      apply complResidue_unique hq y
      have hsplit : coordSum A = y.1 + coordSum (A.erase (j, y)) := by
        dsimp [coordSum]
        rw [← Finset.add_sum_erase A (fun q_pt => q_pt.2.1) hjyA]
      rwa [← hsplit]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), her_occ, ?_⟩
    dsimp
    rw [← hy_compl]
    exact Finset.notMem_erase (j, y) A
  · intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨-, hnot⟩
    exact Finset.erase_insert hnot
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨A, hA, hpMap⟩
    rcases Finset.mem_map.mp hpMap with ⟨y, hyFib, hpEq⟩
    rw [pairRightEmbedding_apply] at hpEq
    subst hpEq
    have hjyA : (j, y) ∈ A := mem_partFiber.mp hyFib
    rcases (Finset.mem_filter.mp hA).2 with ⟨-, hmodA⟩
    have hy_compl : y = complResidue hq (coordSum (A.erase (j, y))) := by
      apply complResidue_unique hq y
      have hsplit : coordSum A = y.1 + coordSum (A.erase (j, y)) := by
        dsimp [coordSum]
        rw [← Finset.add_sum_erase A (fun q_pt => q_pt.2.1) hjyA]
      rwa [← hsplit]
    dsimp
    rw [← hy_compl, Finset.insert_erase hjyA]

end GridZeroSumTemplates

section GiraudWalshHypergraph32

/-- Injection of `Fin 16` into the first `16` parts (`A`-side) of `Fin 32`. -/
def inl32 (u : Fin 16) : Fin 32 := ⟨u.1, by omega⟩

/-- Injection of `Fin 16` into the last `16` parts (`B`-side) of `Fin 32`. -/
def inr32 (v : Fin 16) : Fin 32 := ⟨16 + v.1, by omega⟩

lemma inl32_injective : Function.Injective inl32 := by
  intro u₁ u₂ h; exact Fin.ext (Fin.mk.inj h)

lemma inr32_injective : Function.Injective inr32 := by
  intro v₁ v₂ h
  have h1 := Fin.mk.inj h
  exact Fin.ext (by omega)

lemma inl32_ne_inr32 (u v : Fin 16) : inl32 u ≠ inr32 v := by
  intro h
  have h1 := Fin.mk.inj h
  omega

/-- Total occupation on the `A`-parts `0..15`. -/
def cntA (f : Fin 32 → ℕ) : ℕ :=
  ∑ u : Fin 16, f (inl32 u)

/-- Total occupation on the `B`-parts `16..31`. -/
def cntB (f : Fin 32 → ℕ) : ℕ :=
  ∑ v : Fin 16, f (inr32 v)

lemma cntA_add_cntB (f : Fin 32 → ℕ) :
    cntA f + cntB f = ∑ i : Fin 32, f i := by
  let eA : Fin 16 ↪ Fin 32 := ⟨inl32, inl32_injective⟩
  let eB : Fin 16 ↪ Fin 32 := ⟨inr32, inr32_injective⟩
  have hdisj : Disjoint (Finset.univ.map eA) (Finset.univ.map eB) := by decide
  have hunion : Finset.univ.map eA ∪ Finset.univ.map eB = (Finset.univ : Finset (Fin 32)) := by
    decide
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

/-- Weighted bit sum on the `A`-parts at bit position `b : Fin 4`. -/
def bitSumA (f : Fin 32 → ℕ) (b : Fin 4) : ℕ :=
  ∑ u : Fin 16, if Nat.testBit u.1 b.1 then f (inl32 u) else 0

/-- Weighted bit sum on the `B`-parts at bit position `b : Fin 4`. -/
def bitSumB (f : Fin 32 → ℕ) (b : Fin 4) : ℕ :=
  ∑ v : Fin 16, if Nat.testBit v.1 b.1 then f (inr32 v) else 0

/-- Bilinear Walsh weight `∑_{b < 4} bitSumA f b * bitSumB f b`. -/
def walshDot (f : Fin 32 → ℕ) : ℕ :=
  ∑ b : Fin 4, bitSumA f b * bitSumB f b

/-- Giraud's `32`-part Walsh–Hadamard `4`-uniform occupation predicate. -/
def isGiraudVec (f : Fin 32 → ℕ) : Bool :=
  (Nat.beq (cntA f) 3 && Nat.beq (cntB f) 1) ||
  (Nat.beq (cntA f) 1 && Nat.beq (cntB f) 3) ||
  (Nat.beq (cntA f) 2 && Nat.beq (cntB f) 2 && Nat.beq (walshDot f % 2) 1)

lemma isGiraudVec_def (f : Fin 32 → ℕ) :
    isGiraudVec f =
      ((Nat.beq (cntA f) 3 && Nat.beq (cntB f) 1) ||
       (Nat.beq (cntA f) 1 && Nat.beq (cntB f) 3) ||
       (Nat.beq (cntA f) 2 && Nat.beq (cntB f) 2 && Nat.beq (walshDot f % 2) 1)) := rfl

lemma cntA_faceVec_inl (u : Fin 32 → ℕ) (x : Fin 16) (hx : 1 ≤ u (inl32 x)) :
    cntA (faceVec u (inl32 x)) = cntA u - 1 := by
  dsimp [cntA, faceVec]
  have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
    (fun y => u (inl32 y)) (Finset.mem_univ x)
  have htot' := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
    (fun y => Function.update u (inl32 x) (u (inl32 x) - 1) (inl32 y)) (Finset.mem_univ x)
  have her : ∑ y ∈ Finset.univ.erase x,
      Function.update u (inl32 x) (u (inl32 x) - 1) (inl32 y) =
      ∑ y ∈ Finset.univ.erase x, u (inl32 y) := by
    refine Finset.sum_congr rfl (fun y hy => ?_)
    exact Function.update_of_ne (fun h => (Finset.mem_erase.mp hy).1 (inl32_injective h)) _ _
  rw [Function.update_self, her] at htot'
  omega

lemma cntB_faceVec_inl (u : Fin 32 → ℕ) (x : Fin 16) :
    cntB (faceVec u (inl32 x)) = cntB u := by
  dsimp [cntB, faceVec]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  exact Function.update_of_ne (inl32_ne_inr32 x v).symm _ _

lemma cntA_faceVec_inr (u : Fin 32 → ℕ) (y : Fin 16) :
    cntA (faceVec u (inr32 y)) = cntA u := by
  dsimp [cntA, faceVec]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact Function.update_of_ne (inl32_ne_inr32 x y) _ _

lemma cntB_faceVec_inr (u : Fin 32 → ℕ) (y : Fin 16) (hy : 1 ≤ u (inr32 y)) :
    cntB (faceVec u (inr32 y)) = cntB u - 1 := by
  dsimp [cntB, faceVec]
  have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
    (fun v => u (inr32 v)) (Finset.mem_univ y)
  have htot' := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
    (fun v => Function.update u (inr32 y) (u (inr32 y) - 1) (inr32 v)) (Finset.mem_univ y)
  have her : ∑ v ∈ Finset.univ.erase y,
      Function.update u (inr32 y) (u (inr32 y) - 1) (inr32 v) =
      ∑ v ∈ Finset.univ.erase y, u (inr32 v) := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    exact Function.update_of_ne (fun h => (Finset.mem_erase.mp hv).1 (inr32_injective h)) _ _
  rw [Function.update_self, her] at htot'
  omega

lemma bitSumA_faceVec_inl_add (u : Fin 32 → ℕ) (x : Fin 16) (hx : 1 ≤ u (inl32 x)) (b : Fin 4) :
    bitSumA (faceVec u (inl32 x)) b + (if Nat.testBit x.1 b.1 then 1 else 0) =
      bitSumA u b := by
  dsimp [bitSumA, faceVec]
  have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
    (fun z => if Nat.testBit z.1 b.1 then u (inl32 z) else 0) (Finset.mem_univ x)
  have htot' := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
    (fun z => if Nat.testBit z.1 b.1 then
      Function.update u (inl32 x) (u (inl32 x) - 1) (inl32 z) else 0) (Finset.mem_univ x)
  have her : ∑ z ∈ Finset.univ.erase x,
      (if Nat.testBit z.1 b.1 then
        Function.update u (inl32 x) (u (inl32 x) - 1) (inl32 z) else 0) =
      ∑ z ∈ Finset.univ.erase x, (if Nat.testBit z.1 b.1 then u (inl32 z) else 0) := by
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [Function.update_of_ne (fun h => (Finset.mem_erase.mp hz).1 (inl32_injective h))]
  rw [Function.update_self, her] at htot'
  by_cases hbit : Nat.testBit x.1 b.1 <;> simp [hbit] at htot htot' ⊢ <;> omega

lemma bitSumB_faceVec_inl (u : Fin 32 → ℕ) (x : Fin 16) (b : Fin 4) :
    bitSumB (faceVec u (inl32 x)) b = bitSumB u b := by
  dsimp [bitSumB, faceVec]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Function.update_of_ne (inl32_ne_inr32 x v).symm]

lemma bitSumA_faceVec_inr (u : Fin 32 → ℕ) (y : Fin 16) (b : Fin 4) :
    bitSumA (faceVec u (inr32 y)) b = bitSumA u b := by
  dsimp [bitSumA, faceVec]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Function.update_of_ne (inl32_ne_inr32 x y)]

lemma bitSumB_faceVec_inr_add (u : Fin 32 → ℕ) (y : Fin 16) (hy : 1 ≤ u (inr32 y)) (b : Fin 4) :
    bitSumB (faceVec u (inr32 y)) b + (if Nat.testBit y.1 b.1 then 1 else 0) =
      bitSumB u b := by
  dsimp [bitSumB, faceVec]
  have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
    (fun z => if Nat.testBit z.1 b.1 then u (inr32 z) else 0) (Finset.mem_univ y)
  have htot' := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
    (fun z => if Nat.testBit z.1 b.1 then
      Function.update u (inr32 y) (u (inr32 y) - 1) (inr32 z) else 0) (Finset.mem_univ y)
  have her : ∑ z ∈ Finset.univ.erase y,
      (if Nat.testBit z.1 b.1 then
        Function.update u (inr32 y) (u (inr32 y) - 1) (inr32 z) else 0) =
      ∑ z ∈ Finset.univ.erase y, (if Nat.testBit z.1 b.1 then u (inr32 z) else 0) := by
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [Function.update_of_ne (fun h => (Finset.mem_erase.mp hz).1 (inr32_injective h))]
  rw [Function.update_self, her] at htot'
  by_cases hbit : Nat.testBit y.1 b.1 <;> simp [hbit] at htot htot' ⊢ <;> omega

/-- Symbolic `K_5^{(4)}`-freeness of Giraud's `32`-part Walsh–Hadamard hypergraph. -/
theorem exists_face_not_isGiraudVec (u : Fin 32 → ℕ) (hu : ∑ i : Fin 32, u i = 5) :
    ∃ j : Fin 32, 1 ≤ u j ∧ isGiraudVec (faceVec u j) = false := by
  have hAB : cntA u + cntB u = 5 := (cntA_add_cntB u).trans hu
  have hexA : 0 < cntA u → ∃ x : Fin 16, 1 ≤ u (inl32 x) := by
    intro hpos
    by_contra hall
    push Not at hall
    have h0 : cntA u = 0 := Finset.sum_eq_zero (fun x _ => by have := hall x; omega)
    omega
  have hexB : 0 < cntB u → ∃ y : Fin 16, 1 ≤ u (inr32 y) := by
    intro hpos
    by_contra hall
    push Not at hall
    have h0 : cntB u = 0 := Finset.sum_eq_zero (fun y _ => by have := hall y; omega)
    omega
  by_cases hcA5 : cntA u = 5
  · rcases hexA (by omega) with ⟨x, hx⟩
    refine ⟨inl32 x, hx, ?_⟩
    have hA := cntA_faceVec_inl u x hx
    have hB := cntB_faceVec_inl u x
    have hcB0 : cntB u = 0 := by omega
    rw [isGiraudVec_def, hA, hB, hcA5, hcB0]; rfl
  · by_cases hcA4 : cntA u = 4
    · rcases hexB (by omega) with ⟨y, hy⟩
      refine ⟨inr32 y, hy, ?_⟩
      have hA := cntA_faceVec_inr u y
      have hB := cntB_faceVec_inr u y hy
      have hcB1 : cntB u = 1 := by omega
      rw [isGiraudVec_def, hA, hB, hcA4, hcB1]; rfl
    · by_cases hcA0 : cntA u = 0
      · rcases hexB (by omega) with ⟨y, hy⟩
        refine ⟨inr32 y, hy, ?_⟩
        have hA := cntA_faceVec_inr u y
        have hB := cntB_faceVec_inr u y hy
        have hcB5 : cntB u = 5 := by omega
        rw [isGiraudVec_def, hA, hB, hcA0, hcB5]; rfl
      · by_cases hcA1 : cntA u = 1
        · rcases hexA (by omega) with ⟨x, hx⟩
          refine ⟨inl32 x, hx, ?_⟩
          have hA := cntA_faceVec_inl u x hx
          have hB := cntB_faceVec_inl u x
          have hcB4 : cntB u = 4 := by omega
          rw [isGiraudVec_def, hA, hB, hcA1, hcB4]; rfl
        · by_cases hcA3 : cntA u = 3
          · have hcB2 : cntB u = 2 := by omega
            have hpt : ∀ x : Fin 16,
                u (inl32 x) * walshDot (faceVec u (inl32 x)) +
                  ∑ b : Fin 4,
                    (if Nat.testBit x.1 b.1 then u (inl32 x) else 0) * bitSumB u b =
                u (inl32 x) * walshDot u := by
              intro x
              by_cases hx0 : u (inl32 x) = 0
              · simp [hx0]
              · have hx1 : 1 ≤ u (inl32 x) := Nat.pos_of_ne_zero hx0
                have hwd : walshDot (faceVec u (inl32 x)) +
                    ∑ b : Fin 4, (if Nat.testBit x.1 b.1 then 1 else 0) * bitSumB u b =
                    walshDot u := by
                  dsimp [walshDot]
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [bitSumB_faceVec_inl u x b, ← Nat.add_mul,
                    bitSumA_faceVec_inl_add u x hx1 b]
                have hmul := congrArg (u (inl32 x) * ·) hwd
                rw [Nat.mul_add, Finset.mul_sum] at hmul
                rw [← hmul]
                apply congrArg (u (inl32 x) * walshDot (faceVec u (inl32 x)) + ·)
                refine Finset.sum_congr rfl (fun b _ => ?_)
                by_cases hb : Nat.testBit x.1 b.1 <;> simp [hb]
            have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 16))) rfl
              (fun x _ => hpt x)
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm] at hsum
            have hmid : (∑ y : Fin 4, ∑ x : Fin 16,
                (if Nat.testBit x.1 y.1 then u (inl32 x) else 0) * bitSumB u y) =
                walshDot u := by
              dsimp [walshDot, bitSumA]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              rw [← Finset.sum_mul]
            have hrhs : (∑ x : Fin 16, u (inl32 x)) * walshDot u = 3 * walshDot u := by
              change cntA u * walshDot u = 3 * walshDot u
              rw [hcA3]
            rw [hmid, hrhs] at hsum
            have heven : ∑ x : Fin 16, u (inl32 x) * walshDot (faceVec u (inl32 x)) =
                2 * walshDot u :=
              Nat.add_right_cancel
                (hsum.trans (by ring : 3 * walshDot u = 2 * walshDot u + walshDot u))
            by_contra hall
            push Not at hall
            have hmod_pt : ∀ x : Fin 16,
                (u (inl32 x) * walshDot (faceVec u (inl32 x))) % 2 = u (inl32 x) % 2 := by
              intro x
              by_cases hx0 : u (inl32 x) = 0
              · simp [hx0]
              · have hx1 : 1 ≤ u (inl32 x) := Nat.pos_of_ne_zero hx0
                have htrue : isGiraudVec (faceVec u (inl32 x)) = true := by
                  cases hgb : isGiraudVec (faceVec u (inl32 x))
                  · exact False.elim (hall (inl32 x) hx1 hgb)
                  · rfl
                have hA := cntA_faceVec_inl u x hx1
                have hB := cntB_faceVec_inl u x
                rw [hcA3] at hA; rw [hcB2] at hB
                have hodd : walshDot (faceVec u (inl32 x)) % 2 = 1 := by
                  have h21 : (Nat.beq (3 - 1) 3 && Nat.beq 2 1) = false := rfl
                  have h23 : (Nat.beq (3 - 1) 1 && Nat.beq 2 3) = false := rfl
                  have h22 : (Nat.beq (3 - 1) 2 && Nat.beq 2 2) = true := rfl
                  rw [isGiraudVec_def, hA, hB, h21, h23, h22,
                    Bool.false_or, Bool.false_or, Bool.true_and] at htrue
                  exact Nat.beq_eq.mp htrue
                rw [Nat.mul_mod, hodd, Nat.mul_one, Nat.mod_mod]
            have hsum_mod :
                (∑ x : Fin 16, u (inl32 x) * walshDot (faceVec u (inl32 x))) % 2 =
                  (∑ x : Fin 16, u (inl32 x)) % 2 := by
              rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun x _ => hmod_pt x),
                ← Finset.sum_nat_mod]
            change (∑ x : Fin 16, u (inl32 x) * walshDot (faceVec u (inl32 x))) % 2 =
              cntA u % 2 at hsum_mod
            rw [heven, hcA3, Nat.mul_mod_right] at hsum_mod
            cases hsum_mod
          · have hcA2 : cntA u = 2 := by omega
            have hcB3 : cntB u = 3 := by omega
            have hpt : ∀ y : Fin 16,
                u (inr32 y) * walshDot (faceVec u (inr32 y)) +
                  ∑ b : Fin 4,
                    bitSumA u b * (if Nat.testBit y.1 b.1 then u (inr32 y) else 0) =
                u (inr32 y) * walshDot u := by
              intro y
              by_cases hy0 : u (inr32 y) = 0
              · simp [hy0]
              · have hy1 : 1 ≤ u (inr32 y) := Nat.pos_of_ne_zero hy0
                have hwd : walshDot (faceVec u (inr32 y)) +
                    ∑ b : Fin 4, bitSumA u b * (if Nat.testBit y.1 b.1 then 1 else 0) =
                    walshDot u := by
                  dsimp [walshDot]
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [bitSumA_faceVec_inr u y b, ← Nat.mul_add,
                    bitSumB_faceVec_inr_add u y hy1 b]
                have hmul := congrArg (u (inr32 y) * ·) hwd
                rw [Nat.mul_add, Finset.mul_sum] at hmul
                rw [← hmul]
                apply congrArg (u (inr32 y) * walshDot (faceVec u (inr32 y)) + ·)
                refine Finset.sum_congr rfl (fun b _ => ?_)
                by_cases hb : Nat.testBit y.1 b.1
                · simp [hb]; ring
                · simp [hb]
            have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 16))) rfl
              (fun y _ => hpt y)
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm] at hsum
            have hmid : (∑ b : Fin 4, ∑ y : Fin 16,
                bitSumA u b * (if Nat.testBit y.1 b.1 then u (inr32 y) else 0)) =
                walshDot u := by
              dsimp [walshDot, bitSumB]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              rw [← Finset.mul_sum]
            have hrhs : (∑ y : Fin 16, u (inr32 y)) * walshDot u = 3 * walshDot u := by
              change cntB u * walshDot u = 3 * walshDot u
              rw [hcB3]
            rw [hmid, hrhs] at hsum
            have heven : ∑ y : Fin 16, u (inr32 y) * walshDot (faceVec u (inr32 y)) =
                2 * walshDot u :=
              Nat.add_right_cancel
                (hsum.trans (by ring : 3 * walshDot u = 2 * walshDot u + walshDot u))
            by_contra hall
            push Not at hall
            have hmod_pt : ∀ y : Fin 16,
                (u (inr32 y) * walshDot (faceVec u (inr32 y))) % 2 = u (inr32 y) % 2 := by
              intro y
              by_cases hy0 : u (inr32 y) = 0
              · simp [hy0]
              · have hy1 : 1 ≤ u (inr32 y) := Nat.pos_of_ne_zero hy0
                have htrue : isGiraudVec (faceVec u (inr32 y)) = true := by
                  cases hgb : isGiraudVec (faceVec u (inr32 y))
                  · exact False.elim (hall (inr32 y) hy1 hgb)
                  · rfl
                have hA := cntA_faceVec_inr u y
                have hB := cntB_faceVec_inr u y hy1
                rw [hcA2] at hA; rw [hcB3] at hB
                have hodd : walshDot (faceVec u (inr32 y)) % 2 = 1 := by
                  have h21 : (Nat.beq 2 3 && Nat.beq (3 - 1) 1) = false := rfl
                  have h23 : (Nat.beq 2 1 && Nat.beq (3 - 1) 3) = false := rfl
                  have h22 : (Nat.beq 2 2 && Nat.beq (3 - 1) 2) = true := rfl
                  rw [isGiraudVec_def, hA, hB, h21, h23, h22,
                    Bool.false_or, Bool.false_or, Bool.true_and] at htrue
                  exact Nat.beq_eq.mp htrue
                rw [Nat.mul_mod, hodd, Nat.mul_one, Nat.mod_mod]
            have hsum_mod :
                (∑ y : Fin 16, u (inr32 y) * walshDot (faceVec u (inr32 y))) % 2 =
                  (∑ y : Fin 16, u (inr32 y)) % 2 := by
              rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun y _ => hmod_pt y),
                ← Finset.sum_nat_mod]
            change (∑ y : Fin 16, u (inr32 y) * walshDot (faceVec u (inr32 y))) % 2 =
              cntB u % 2 at hsum_mod
            rw [heven, hcB3, Nat.mul_mod_right] at hsum_mod
            cases hsum_mod

end GiraudWalshHypergraph32

section EquivariantAGL16Engine

/-- Depth-`4` binary-tree sum over `0..15`. -/
def sum16 (f : ℕ → ℕ) : ℕ :=
  ((f 0 + f 1) + (f 2 + f 3)) + ((f 4 + f 5) + (f 6 + f 7)) +
  (((f 8 + f 9) + (f 10 + f 11)) + ((f 12 + f 13) + (f 14 + f 15)))

/-- Depth-`4` binary-tree sum over `0..14`. -/
def sum15 (f : ℕ → ℕ) : ℕ :=
  ((f 0 + f 1) + (f 2 + f 3)) + ((f 4 + f 5) + (f 6 + f 7)) +
  (((f 8 + f 9) + (f 10 + f 11)) + ((f 12 + f 13) + f 14))

/-- Depth-`4` binary-tree universal check over `0..15`. -/
def all16 (f : ℕ → Bool) : Bool :=
  ((f 0 && f 1) && (f 2 && f 3)) && ((f 4 && f 5) && (f 6 && f 7)) &&
  (((f 8 && f 9) && (f 10 && f 11)) && ((f 12 && f 13) && (f 14 && f 15)))

/-- Depth-`4` binary-tree universal check over `0..14`. -/
def all15 (f : ℕ → Bool) : Bool :=
  ((f 0 && f 1) && (f 2 && f 3)) && ((f 4 && f 5) && (f 6 && f 7)) &&
  (((f 8 && f 9) && (f 10 && f 11)) && ((f 12 && f 13) && f 14))

lemma all16_eq_true_iff (f : ℕ → Bool) :
    all16 f = true ↔ ∀ a : Fin 16, f a.1 = true := by
  dsimp [all16]
  simp only [Bool.and_eq_true]
  constructor
  · intro h ⟨a, ha⟩
    interval_cases a <;> tauto
  · intro h
    exact ⟨⟨⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩, ⟨⟨h 4, h 5⟩, ⟨h 6, h 7⟩⟩⟩,
           ⟨⟨⟨h 8, h 9⟩, ⟨h 10, h 11⟩⟩, ⟨⟨h 12, h 13⟩, ⟨h 14, h 15⟩⟩⟩⟩

lemma all15_eq_true_iff (f : ℕ → Bool) :
    all15 f = true ↔ ∀ k : Fin 15, f k.1 = true := by
  dsimp [all15]
  simp only [Bool.and_eq_true]
  constructor
  · intro h ⟨k, hk⟩
    interval_cases k <;> tauto
  · intro h
    exact ⟨⟨⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩, ⟨⟨h 4, h 5⟩, ⟨h 6, h 7⟩⟩⟩,
           ⟨⟨⟨h 8, h 9⟩, ⟨h 10, h 11⟩⟩, ⟨⟨h 12, h 13⟩, h 14⟩⟩⟩

lemma sum16_eq_finset_sum (f : ℕ → ℕ) :
    sum16 f = ∑ a : Fin 16, f a.1 := by
  iterate 16 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_zero]
  simp only [Fin.val_succ, Fin.val_zero]
  dsimp [sum16]
  ring

lemma sum15_eq_finset_sum (f : ℕ → ℕ) :
    sum15 f = ∑ k : Fin 15, f k.1 := by
  iterate 15 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_zero]
  simp only [Fin.val_succ, Fin.val_zero]
  dsimp [sum15]
  ring

/-- Depth-`8` binary-tree evaluator for `u ↦ L_1^k u` on `0..15` (`0 ≤ k < 15`). -/
def powL1Tree (k u : ℕ) : ℕ :=
  (cond (Nat.ble k 7) (cond (Nat.ble k 3) (cond (Nat.ble k 1) (cond (Nat.ble k 0) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 1) (cond (Nat.ble u 2) 2 3)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 4 5) (cond (Nat.ble u 6) 6 7))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 8 9) (cond (Nat.ble u 10) 10 11)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 12 13) (cond (Nat.ble u 14) 14 15)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 2) (cond (Nat.ble u 2) 4 6)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 8 10) (cond (Nat.ble u 6) 12 14))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 3 1) (cond (Nat.ble u 10) 7 5)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 11 9) (cond (Nat.ble u 14) 15 13))))) (cond (Nat.ble k 2) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 4) (cond (Nat.ble u 2) 8 12)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 3 7) (cond (Nat.ble u 6) 11 15))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 6 2) (cond (Nat.ble u 10) 14 10)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 5 1) (cond (Nat.ble u 14) 13 9)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 8) (cond (Nat.ble u 2) 3 11)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 6 14) (cond (Nat.ble u 6) 5 13))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 12 4) (cond (Nat.ble u 10) 15 7)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 10 2) (cond (Nat.ble u 14) 9 1)))))) (cond (Nat.ble k 5) (cond (Nat.ble k 4) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 3) (cond (Nat.ble u 2) 6 5)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 12 15) (cond (Nat.ble u 6) 10 9))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 11 8) (cond (Nat.ble u 10) 13 14)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 7 4) (cond (Nat.ble u 14) 1 2)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 6) (cond (Nat.ble u 2) 12 10)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 11 13) (cond (Nat.ble u 6) 7 1))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 5 3) (cond (Nat.ble u 10) 9 15)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 14 8) (cond (Nat.ble u 14) 2 4))))) (cond (Nat.ble k 6) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 12) (cond (Nat.ble u 2) 11 7)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 5 9) (cond (Nat.ble u 6) 14 2))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 10 6) (cond (Nat.ble u 10) 1 13)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 15 3) (cond (Nat.ble u 14) 4 8)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 11) (cond (Nat.ble u 2) 5 14)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 10 1) (cond (Nat.ble u 6) 15 4))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 7 12) (cond (Nat.ble u 10) 2 9)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 13 6) (cond (Nat.ble u 14) 8 3))))))) (cond (Nat.ble k 11) (cond (Nat.ble k 9) (cond (Nat.ble k 8) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 5) (cond (Nat.ble u 2) 10 15)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 7 2) (cond (Nat.ble u 6) 13 8))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 14 11) (cond (Nat.ble u 10) 4 1)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 9 12) (cond (Nat.ble u 14) 3 6)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 10) (cond (Nat.ble u 2) 7 13)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 14 4) (cond (Nat.ble u 6) 9 3))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 15 5) (cond (Nat.ble u 10) 8 2)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 1 11) (cond (Nat.ble u 14) 6 12))))) (cond (Nat.ble k 10) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 7) (cond (Nat.ble u 2) 14 9)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 15 8) (cond (Nat.ble u 6) 1 6))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 13 10) (cond (Nat.ble u 10) 3 4)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 2 5) (cond (Nat.ble u 14) 12 11)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 14) (cond (Nat.ble u 2) 15 1)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 13 3) (cond (Nat.ble u 6) 2 12))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 9 7) (cond (Nat.ble u 10) 6 8)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 4 10) (cond (Nat.ble u 14) 11 5)))))) (cond (Nat.ble k 13) (cond (Nat.ble k 12) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 15) (cond (Nat.ble u 2) 13 2)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 9 6) (cond (Nat.ble u 6) 4 11))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 1 14) (cond (Nat.ble u 10) 12 3)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 8 7) (cond (Nat.ble u 14) 5 10)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 13) (cond (Nat.ble u 2) 9 4)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 1 12) (cond (Nat.ble u 6) 8 5))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 2 15) (cond (Nat.ble u 10) 11 6)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 3 14) (cond (Nat.ble u 14) 10 7))))) (cond (Nat.ble k 14) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 9) (cond (Nat.ble u 2) 1 8)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 2 11) (cond (Nat.ble u 6) 3 10))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 4 13) (cond (Nat.ble u 10) 5 12)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 6 15) (cond (Nat.ble u 14) 7 14)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 1) (cond (Nat.ble u 2) 2 3)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 4 5) (cond (Nat.ble u 6) 6 7))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 8 9) (cond (Nat.ble u 10) 10 11)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 12 13) (cond (Nat.ble u 14) 14 15))))))))

/-- Depth-`8` binary-tree evaluator for `v ↦ R_1^k v` on `0..15` (`0 ≤ k < 15`). -/
def powR1Tree (k u : ℕ) : ℕ :=
  (cond (Nat.ble k 7) (cond (Nat.ble k 3) (cond (Nat.ble k 1) (cond (Nat.ble k 0) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 1) (cond (Nat.ble u 2) 2 3)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 4 5) (cond (Nat.ble u 6) 6 7))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 8 9) (cond (Nat.ble u 10) 10 11)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 12 13) (cond (Nat.ble u 14) 14 15)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 3) (cond (Nat.ble u 2) 4 7)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 8 11) (cond (Nat.ble u 6) 12 15))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 1 2) (cond (Nat.ble u 10) 5 6)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 9 10) (cond (Nat.ble u 14) 13 14))))) (cond (Nat.ble k 2) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 7) (cond (Nat.ble u 2) 8 15)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 1 6) (cond (Nat.ble u 6) 9 14))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 3 4) (cond (Nat.ble u 10) 11 12)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 2 5) (cond (Nat.ble u 14) 10 13)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 15) (cond (Nat.ble u 2) 1 14)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 3 12) (cond (Nat.ble u 6) 2 13))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 7 8) (cond (Nat.ble u 10) 6 9)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 4 11) (cond (Nat.ble u 14) 5 10)))))) (cond (Nat.ble k 5) (cond (Nat.ble k 4) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 14) (cond (Nat.ble u 2) 3 13)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 7 9) (cond (Nat.ble u 6) 4 10))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 15 1) (cond (Nat.ble u 10) 12 2)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 8 6) (cond (Nat.ble u 14) 11 5)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 13) (cond (Nat.ble u 2) 7 10)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 15 2) (cond (Nat.ble u 6) 8 5))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 14 3) (cond (Nat.ble u 10) 9 4)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 1 12) (cond (Nat.ble u 14) 6 11))))) (cond (Nat.ble k 6) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 10) (cond (Nat.ble u 2) 15 5)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 14 4) (cond (Nat.ble u 6) 1 11))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 13 7) (cond (Nat.ble u 10) 2 8)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 3 9) (cond (Nat.ble u 14) 12 6)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 5) (cond (Nat.ble u 2) 14 11)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 13 8) (cond (Nat.ble u 6) 3 6))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 10 15) (cond (Nat.ble u 10) 4 1)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 7 2) (cond (Nat.ble u 14) 9 12))))))) (cond (Nat.ble k 11) (cond (Nat.ble k 9) (cond (Nat.ble k 8) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 11) (cond (Nat.ble u 2) 13 6)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 10 1) (cond (Nat.ble u 6) 7 12))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 5 14) (cond (Nat.ble u 10) 8 3)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 15 4) (cond (Nat.ble u 14) 2 9)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 6) (cond (Nat.ble u 2) 10 12)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 5 3) (cond (Nat.ble u 6) 15 9))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 11 13) (cond (Nat.ble u 10) 1 7)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 14 8) (cond (Nat.ble u 14) 4 2))))) (cond (Nat.ble k 10) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 12) (cond (Nat.ble u 2) 5 9)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 11 7) (cond (Nat.ble u 6) 14 2))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 6 10) (cond (Nat.ble u 10) 3 15)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 13 1) (cond (Nat.ble u 14) 8 4)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 9) (cond (Nat.ble u 2) 11 2)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 6 15) (cond (Nat.ble u 6) 13 4))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 12 5) (cond (Nat.ble u 10) 7 14)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 10 3) (cond (Nat.ble u 14) 1 8)))))) (cond (Nat.ble k 13) (cond (Nat.ble k 12) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 2) (cond (Nat.ble u 2) 6 4)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 12 14) (cond (Nat.ble u 6) 10 8))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 9 11) (cond (Nat.ble u 10) 15 13)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 5 7) (cond (Nat.ble u 14) 3 1)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 4) (cond (Nat.ble u 2) 12 8)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 9 13) (cond (Nat.ble u 6) 5 1))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 2 6) (cond (Nat.ble u 10) 14 10)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 11 15) (cond (Nat.ble u 14) 7 3))))) (cond (Nat.ble k 14) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 8) (cond (Nat.ble u 2) 9 1)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 2 10) (cond (Nat.ble u 6) 11 3))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 4 12) (cond (Nat.ble u 10) 13 5)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 6 14) (cond (Nat.ble u 14) 15 7)))) (cond (Nat.ble u 7) (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) 0 1) (cond (Nat.ble u 2) 2 3)) (cond (Nat.ble u 5) (cond (Nat.ble u 4) 4 5) (cond (Nat.ble u 6) 6 7))) (cond (Nat.ble u 11) (cond (Nat.ble u 9) (cond (Nat.ble u 8) 8 9) (cond (Nat.ble u 10) 10 11)) (cond (Nat.ble u 13) (cond (Nat.ble u 12) 12 13) (cond (Nat.ble u 14) 14 15))))))))

/-- Pure-`ℕ` action of `(k, a) ∈ AGL_1(𝔽_{16})` on `0..31`. -/
def aglActFast (k a i : ℕ) : ℕ :=
  cond (Nat.ble i 15) ((powL1Tree k i) ^^^ a) (16 + powR1Tree k (i - 16))

lemma powL1Tree_lt16_bool :
    all15 (fun k => all16 (fun u => Nat.ble (powL1Tree k u) 15)) = true := by decide

lemma powR1Tree_lt16_bool :
    all15 (fun k => all16 (fun v => Nat.ble (powR1Tree k v) 15)) = true := by decide

lemma powL1Tree_lt16 (k : Fin 15) (u : Fin 16) : powL1Tree k.1 u.1 < 16 :=
  Nat.lt_succ_of_le (Nat.ble_eq.mp
    ((all16_eq_true_iff _).mp ((all15_eq_true_iff _).mp powL1Tree_lt16_bool k) u))

lemma powR1Tree_lt16 (k : Fin 15) (v : Fin 16) : powR1Tree k.1 v.1 < 16 :=
  Nat.lt_succ_of_le (Nat.ble_eq.mp
    ((all16_eq_true_iff _).mp ((all15_eq_true_iff _).mp powR1Tree_lt16_bool k) v))

private lemma powL1Tree_zero : ∀ u : Fin 16, powL1Tree 0 u.1 = u.1 := by decide
private lemma powR1Tree_zero : ∀ v : Fin 16, powR1Tree 0 v.1 = v.1 := by decide

private lemma powL1Tree_step_bool :
    all15 (fun k => all16 (fun u =>
      Nat.beq (powL1Tree 1 (powL1Tree k u)) (powL1Tree ((k + 1) % 15) u))) = true := by
  decide

private lemma powR1Tree_step_bool :
    all15 (fun k => all16 (fun v =>
      Nat.beq (powR1Tree 1 (powR1Tree k v)) (powR1Tree ((k + 1) % 15) v))) = true := by
  decide

private lemma powL1Tree_xor_one_bool :
    all16 (fun u => all16 (fun a =>
      Nat.beq (powL1Tree 1 (u ^^^ a)) (powL1Tree 1 u ^^^ powL1Tree 1 a))) = true := by
  decide

private lemma powL1Tree_step (k : Fin 15) (u : Fin 16) :
    powL1Tree ((k.1 + 1) % 15) u.1 = powL1Tree 1 (powL1Tree k.1 u.1) :=
  (Nat.beq_eq.mp ((all16_eq_true_iff _).mp
    ((all15_eq_true_iff _).mp powL1Tree_step_bool k) u)).symm

private lemma powR1Tree_step (k : Fin 15) (v : Fin 16) :
    powR1Tree ((k.1 + 1) % 15) v.1 = powR1Tree 1 (powR1Tree k.1 v.1) :=
  (Nat.beq_eq.mp ((all16_eq_true_iff _).mp
    ((all15_eq_true_iff _).mp powR1Tree_step_bool k) v)).symm

private lemma powL1Tree_add_aux :
    ∀ (m : ℕ) (k₂ : Fin 15) (u : Fin 16),
      powL1Tree (m % 15) (powL1Tree k₂.1 u.1) = powL1Tree ((m + k₂.1) % 15) u.1
  | 0, k₂, u => by
    have hk : (0 + k₂.1) % 15 = k₂.1 := by have := k₂.2; omega
    rw [Nat.zero_mod, hk]
    exact powL1Tree_zero ⟨powL1Tree k₂.1 u.1, powL1Tree_lt16 k₂ u⟩
  | m + 1, k₂, u => by
    have hm1 : (m + 1) % 15 = ((m % 15) + 1) % 15 := by omega
    have hm2 : (m + 1 + k₂.1) % 15 = (((m + k₂.1) % 15) + 1) % 15 := by omega
    rw [hm1,
      powL1Tree_step ⟨m % 15, Nat.mod_lt _ (by omega)⟩
        ⟨powL1Tree k₂.1 u.1, powL1Tree_lt16 k₂ u⟩,
      powL1Tree_add_aux m k₂ u,
      hm2,
      powL1Tree_step ⟨(m + k₂.1) % 15, Nat.mod_lt _ (by omega)⟩ u]

private lemma powR1Tree_add_aux :
    ∀ (m : ℕ) (k₂ : Fin 15) (v : Fin 16),
      powR1Tree (m % 15) (powR1Tree k₂.1 v.1) = powR1Tree ((m + k₂.1) % 15) v.1
  | 0, k₂, v => by
    have hk : (0 + k₂.1) % 15 = k₂.1 := by have := k₂.2; omega
    rw [Nat.zero_mod, hk]
    exact powR1Tree_zero ⟨powR1Tree k₂.1 v.1, powR1Tree_lt16 k₂ v⟩
  | m + 1, k₂, v => by
    have hm1 : (m + 1) % 15 = ((m % 15) + 1) % 15 := by omega
    have hm2 : (m + 1 + k₂.1) % 15 = (((m + k₂.1) % 15) + 1) % 15 := by omega
    rw [hm1,
      powR1Tree_step ⟨m % 15, Nat.mod_lt _ (by omega)⟩
        ⟨powR1Tree k₂.1 v.1, powR1Tree_lt16 k₂ v⟩,
      powR1Tree_add_aux m k₂ v,
      hm2,
      powR1Tree_step ⟨(m + k₂.1) % 15, Nat.mod_lt _ (by omega)⟩ v]

private lemma powL1Tree_add (k₁ k₂ : Fin 15) (u : Fin 16) :
    powL1Tree k₁.1 (powL1Tree k₂.1 u.1) = powL1Tree ((k₁.1 + k₂.1) % 15) u.1 := by
  have h := powL1Tree_add_aux k₁.1 k₂ u
  rwa [Nat.mod_eq_of_lt k₁.2] at h

private lemma powR1Tree_add (k₁ k₂ : Fin 15) (v : Fin 16) :
    powR1Tree k₁.1 (powR1Tree k₂.1 v.1) = powR1Tree ((k₁.1 + k₂.1) % 15) v.1 := by
  have h := powR1Tree_add_aux k₁.1 k₂ v
  rwa [Nat.mod_eq_of_lt k₁.2] at h

private lemma powL1Tree_xor_one (u a : Fin 16) :
    powL1Tree 1 (u.1 ^^^ a.1) = powL1Tree 1 u.1 ^^^ powL1Tree 1 a.1 :=
  Nat.beq_eq.mp ((all16_eq_true_iff _).mp
    ((all16_eq_true_iff _).mp powL1Tree_xor_one_bool u) a)

private lemma powL1Tree_xor_aux :
    ∀ (m : ℕ) (u a : Fin 16),
      powL1Tree (m % 15) (u.1 ^^^ a.1) =
        powL1Tree (m % 15) u.1 ^^^ powL1Tree (m % 15) a.1
  | 0, u, a => by
    rw [Nat.zero_mod,
      powL1Tree_zero ⟨u.1 ^^^ a.1, Nat.xor_lt_two_pow (n := 4) u.2 a.2⟩,
      powL1Tree_zero u, powL1Tree_zero a]
  | m + 1, u, a => by
    let km : Fin 15 := ⟨m % 15, Nat.mod_lt _ (by omega)⟩
    have hm1 : (m + 1) % 15 = (km.1 + 1) % 15 := by dsimp [km]; omega
    rw [hm1,
      powL1Tree_step km ⟨u.1 ^^^ a.1, Nat.xor_lt_two_pow (n := 4) u.2 a.2⟩,
      powL1Tree_step km u,
      powL1Tree_step km a]
    dsimp [km]
    rw [powL1Tree_xor_aux m u a]
    exact powL1Tree_xor_one ⟨powL1Tree (m % 15) u.1, powL1Tree_lt16 km u⟩
      ⟨powL1Tree (m % 15) a.1, powL1Tree_lt16 km a⟩

private lemma powL1Tree_xor (k : Fin 15) (u a : Fin 16) :
    powL1Tree k.1 (u.1 ^^^ a.1) = powL1Tree k.1 u.1 ^^^ powL1Tree k.1 a.1 := by
  have h := powL1Tree_xor_aux k.1 u a
  rwa [Nat.mod_eq_of_lt k.2] at h

lemma aglActFast_lt32 (g : Fin 15 × Fin 16) (i : Fin 32) :
    aglActFast g.1.1 g.2.1 i.1 < 32 := by
  dsimp [aglActFast]
  cases hble : Nat.ble i.1 15
  · have hge : 16 ≤ i.1 := by
      by_contra hlt
      have hb : Nat.ble i.1 15 = true := Nat.ble_eq.mpr (by omega)
      rw [hb] at hble; cases hble
    have hlt16 : i.1 - 16 < 16 := by have := i.2; omega
    have hr := powR1Tree_lt16 g.1 ⟨i.1 - 16, hlt16⟩
    dsimp at hr
    simp only [Bool.cond_false]
    omega
  · have hle : i.1 ≤ 15 := Nat.ble_eq.mp hble
    have hl := powL1Tree_lt16 g.1 ⟨i.1, by omega⟩
    have hxor : (powL1Tree g.1.1 i.1) ^^^ g.2.1 < 16 :=
      Nat.xor_lt_two_pow (n := 4) hl g.2.2
    simp only [Bool.cond_true]
    omega

/-- Action of `g ∈ AGL_1(𝔽_{16}) ≅ Fin 15 × Fin 16` on `Fin 32`. -/
def aglActIdx (g : Fin 15 × Fin 16) (i : Fin 32) : Fin 32 :=
  ⟨aglActFast g.1.1 g.2.1 i.1, aglActFast_lt32 g i⟩

/-- Identity element of `AGL_1(𝔽_{16})`. -/
def idG : Fin 15 × Fin 16 := (0, 0)

/-- Group inverse in `AGL_1(𝔽_{16})`. -/
def invG (g : Fin 15 × Fin 16) : Fin 15 × Fin 16 :=
  let k' : Fin 15 := ⟨(15 - g.1.1) % 15, Nat.mod_lt _ (by omega)⟩
  (k', ⟨powL1Tree k'.1 g.2.1, powL1Tree_lt16 k' g.2⟩)

/-- Group multiplication in `AGL_1(𝔽_{16})`. -/
def mulG (g₁ g₂ : Fin 15 × Fin 16) : Fin 15 × Fin 16 :=
  (⟨(g₁.1.1 + g₂.1.1) % 15, Nat.mod_lt _ (by omega)⟩,
   ⟨powL1Tree g₁.1.1 g₂.2.1 ^^^ g₁.2.1,
    Nat.xor_lt_two_pow (n := 4) (powL1Tree_lt16 g₁.1 g₂.2) g₁.2.2⟩)

lemma aglActIdx_idG (i : Fin 32) : aglActIdx idG i = i := by
  revert i; decide

lemma mulG_idG_left (g : Fin 15 × Fin 16) : mulG idG g = g := by
  rcases g with ⟨k, a⟩
  apply Prod.ext
  · apply Fin.ext; dsimp [mulG, idG]; omega
  · apply Fin.ext; dsimp [mulG, idG]; rw [powL1Tree_zero a, Nat.xor_zero]

lemma mulG_invG_left (g : Fin 15 × Fin 16) : mulG (invG g) g = idG := by
  rcases g with ⟨k, a⟩
  have hkmod : ((15 - k.1) % 15 + k.1) % 15 = 0 := by have := k.2; omega
  apply Prod.ext
  · exact Fin.ext hkmod
  · apply Fin.ext
    dsimp [mulG, invG, idG]
    exact Nat.xor_self _

lemma mulG_invG_right (g : Fin 15 × Fin 16) : mulG g (invG g) = idG := by
  rcases g with ⟨k, a⟩
  let k' : Fin 15 := ⟨(15 - k.1) % 15, Nat.mod_lt _ (by omega)⟩
  have hkmod : (k.1 + k'.1) % 15 = 0 := by dsimp [k']; have := k.2; omega
  apply Prod.ext
  · exact Fin.ext hkmod
  · apply Fin.ext
    change powL1Tree k.1 (powL1Tree k'.1 a.1) ^^^ a.1 = 0
    rw [powL1Tree_add k k' a, hkmod, powL1Tree_zero a, Nat.xor_self]

lemma mulG_assoc (g₁ g₂ g₃ : Fin 15 × Fin 16) :
    mulG (mulG g₁ g₂) g₃ = mulG g₁ (mulG g₂ g₃) := by
  apply Prod.ext
  · apply Fin.ext
    dsimp [mulG]
    omega
  · apply Fin.ext
    dsimp [mulG]
    have hxor := powL1Tree_xor g₁.1 ⟨powL1Tree g₂.1.1 g₃.2.1, powL1Tree_lt16 g₂.1 g₃.2⟩ g₂.2
    have hadd := powL1Tree_add g₁.1 g₂.1 g₃.2
    dsimp at hxor hadd
    rw [hxor, hadd, Nat.xor_assoc]

lemma aglActIdx_mulG (g₁ g₂ : Fin 15 × Fin 16) (i : Fin 32) :
    aglActIdx (mulG g₁ g₂) i = aglActIdx g₁ (aglActIdx g₂ i) := by
  apply Fin.ext
  dsimp [aglActIdx, aglActFast, mulG]
  cases hble : Nat.ble i.1 15
  · have hge : 16 ≤ i.1 := by
      by_contra hlt
      have hb : Nat.ble i.1 15 = true := Nat.ble_eq.mpr (by omega)
      rw [hb] at hble; cases hble
    let v : Fin 16 := ⟨i.1 - 16, by have := i.2; omega⟩
    have hb2 : Nat.ble (16 + powR1Tree g₂.1.1 v.1) 15 = false := by
      apply Bool.eq_false_iff.mpr
      intro htr
      have := Nat.ble_eq.mp htr; omega
    change 16 + powR1Tree ((g₁.1.1 + g₂.1.1) % 15) v.1 =
      cond (Nat.ble (16 + powR1Tree g₂.1.1 v.1) 15) _ _
    simp only [hb2, Bool.cond_false]
    have hsub : 16 + powR1Tree g₂.1.1 v.1 - 16 = powR1Tree g₂.1.1 v.1 := by omega
    rw [hsub, powR1Tree_add g₁.1 g₂.1 v]
  · let u : Fin 16 := ⟨i.1, Nat.lt_succ_of_le (Nat.ble_eq.mp hble)⟩
    have h2lt : (powL1Tree g₂.1.1 u.1 ^^^ g₂.2.1) < 16 :=
      Nat.xor_lt_two_pow (n := 4) (powL1Tree_lt16 g₂.1 u) g₂.2.2
    have hb2 : Nat.ble (powL1Tree g₂.1.1 u.1 ^^^ g₂.2.1) 15 = true :=
      Nat.ble_eq.mpr (by omega)
    change powL1Tree ((g₁.1.1 + g₂.1.1) % 15) u.1 ^^^ (powL1Tree g₁.1.1 g₂.2.1 ^^^ g₁.2.1) =
      cond (Nat.ble (powL1Tree g₂.1.1 u.1 ^^^ g₂.2.1) 15) _ _
    simp only [hb2, Bool.cond_true]
    have hxor := powL1Tree_xor g₁.1 ⟨powL1Tree g₂.1.1 u.1, powL1Tree_lt16 g₂.1 u⟩ g₂.2
    dsimp at hxor
    rw [hxor, powL1Tree_add g₁.1 g₂.1 u, Nat.xor_assoc]

lemma aglActIdx_invG_left (g : Fin 15 × Fin 16) (i : Fin 32) :
    aglActIdx (invG g) (aglActIdx g i) = i := by
  rw [← aglActIdx_mulG, mulG_invG_left, aglActIdx_idG]

lemma aglActIdx_invG_right (g : Fin 15 × Fin 16) (i : Fin 32) :
    aglActIdx g (aglActIdx (invG g) i) = i := by
  rw [← aglActIdx_mulG, mulG_invG_right, aglActIdx_idG]

lemma aglActIdx_injective (g : Fin 15 × Fin 16) : Function.Injective (aglActIdx g) := by
  intro i₁ i₂ h
  have := congrArg (aglActIdx (invG g)) h
  rwa [aglActIdx_invG_left, aglActIdx_invG_left] at this

/-- Induced action of `g ∈ AGL_1(𝔽_{16})` on occupation vectors `v : Fin 32 → ℕ`. -/
def actVec (g : Fin 15 × Fin 16) (v : Fin 32 → ℕ) : Fin 32 → ℕ :=
  fun i => v (aglActIdx (invG g) i)

lemma actVec_apply_actIdx (g : Fin 15 × Fin 16) (v : Fin 32 → ℕ) (j : Fin 32) :
    actVec g v (aglActIdx g j) = v j := by
  dsimp [actVec]; rw [aglActIdx_invG_left]

lemma actVec_idG (v : Fin 32 → ℕ) : actVec idG v = v := by
  ext i
  have hid : invG idG = idG := by decide
  dsimp [actVec]; rw [hid, aglActIdx_idG]

lemma actVec_mulG (g₁ g₂ : Fin 15 × Fin 16) (v : Fin 32 → ℕ) :
    actVec (mulG g₁ g₂) v = actVec g₁ (actVec g₂ v) := by
  ext i
  dsimp [actVec]
  congr 1
  apply aglActIdx_injective (mulG g₁ g₂)
  rw [aglActIdx_invG_right, aglActIdx_mulG, aglActIdx_invG_right, aglActIdx_invG_right]

lemma actVec_invG_left (g : Fin 15 × Fin 16) (v : Fin 32 → ℕ) :
    actVec (invG g) (actVec g v) = v := by
  rw [← actVec_mulG, mulG_invG_left, actVec_idG]

lemma faceVec_actVec (g : Fin 15 × Fin 16) (w : Fin 32 → ℕ) (j : Fin 32) :
    faceVec (actVec g w) (aglActIdx g j) = actVec g (faceVec w j) := by
  ext i
  dsimp [faceVec, actVec]
  by_cases hi : i = aglActIdx g j
  · subst hi
    rw [Function.update_self, aglActIdx_invG_left, Function.update_self]
  · have hne : aglActIdx (invG g) i ≠ j := by
      intro hEq; apply hi; rw [← hEq, aglActIdx_invG_right]
    rw [Function.update_of_ne hi, Function.update_of_ne hne]
    rfl

/-- Induced `A`-part permutation `u ↦ L_1^k u ⊕ a` on `Fin 16`. -/
def permA (g : Fin 15 × Fin 16) (u : Fin 16) : Fin 16 :=
  ⟨powL1Tree g.1.1 u.1 ^^^ g.2.1,
    Nat.xor_lt_two_pow (n := 4) (powL1Tree_lt16 g.1 u) g.2.2⟩

/-- Induced `B`-part permutation `v ↦ R_1^k v` on `Fin 16`. -/
def permB (g : Fin 15 × Fin 16) (v : Fin 16) : Fin 16 :=
  ⟨powR1Tree g.1.1 v.1, powR1Tree_lt16 g.1 v⟩

private lemma aglActIdx_inl32 (g : Fin 15 × Fin 16) (u : Fin 16) :
    aglActIdx g (inl32 u) = inl32 (permA g u) := by
  apply Fin.ext
  dsimp [aglActIdx, aglActFast, inl32, permA]
  have hb : Nat.ble u.1 15 = true := Nat.ble_eq.mpr (by have := u.2; omega)
  rw [hb]; rfl

private lemma aglActIdx_inr32 (g : Fin 15 × Fin 16) (v : Fin 16) :
    aglActIdx g (inr32 v) = inr32 (permB g v) := by
  apply Fin.ext
  dsimp [aglActIdx, aglActFast, inr32, permB]
  have hb : Nat.ble (16 + v.1) 15 = false := by
    apply Bool.eq_false_iff.mpr
    intro htr; have := Nat.ble_eq.mp htr; omega
  simp only [hb, Bool.cond_false]
  have hsub : 16 + v.1 - 16 = v.1 := by omega
  rw [hsub]

private lemma permA_invG_left (g : Fin 15 × Fin 16) (u : Fin 16) :
    permA (invG g) (permA g u) = u := by
  apply inl32_injective
  rw [← aglActIdx_inl32, ← aglActIdx_inl32, aglActIdx_invG_left]

private lemma permA_invG_right (g : Fin 15 × Fin 16) (u : Fin 16) :
    permA g (permA (invG g) u) = u := by
  apply inl32_injective
  rw [← aglActIdx_inl32, ← aglActIdx_inl32, aglActIdx_invG_right]

private lemma permB_invG_left (g : Fin 15 × Fin 16) (v : Fin 16) :
    permB (invG g) (permB g v) = v := by
  apply inr32_injective
  rw [← aglActIdx_inr32, ← aglActIdx_inr32, aglActIdx_invG_left]

private lemma permB_invG_right (g : Fin 15 × Fin 16) (v : Fin 16) :
    permB g (permB (invG g) v) = v := by
  apply inr32_injective
  rw [← aglActIdx_inr32, ← aglActIdx_inr32, aglActIdx_invG_right]

private lemma testBit_eq_one_iff (x b : ℕ) :
    ((x >>> b) &&& 1) = (if Nat.testBit x b then 1 else 0) := by
  change ((x >>> b) &&& 1) = if ((1 &&& (x >>> b)) != 0) = true then 1 else 0
  rw [Nat.and_comm 1 (x >>> b)]
  have hle : ((x >>> b) &&& 1) ≤ 1 := Nat.and_le_right
  rcases (show ((x >>> b) &&& 1) = 0 ∨ ((x >>> b) &&& 1) = 1 by omega) with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

private def dot4 (u v : Fin 16) : ℕ :=
  ∑ b : Fin 4, (if Nat.testBit u.1 b.1 then 1 else 0) * (if Nat.testBit v.1 b.1 then 1 else 0)

private def dot4Nat (u v : ℕ) : ℕ :=
  ((u &&& 1) * (v &&& 1)) +
  (((u >>> 1) &&& 1) * ((v >>> 1) &&& 1)) +
  (((u >>> 2) &&& 1) * ((v >>> 2) &&& 1)) +
  (((u >>> 3) &&& 1) * ((v >>> 3) &&& 1))

private lemma dot4_eq_dot4Nat (u v : Fin 16) : dot4 u v = dot4Nat u.1 v.1 := by
  dsimp [dot4, dot4Nat]
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
    ← testBit_eq_one_iff, Nat.shiftRight_zero]

private lemma walshDot_eq_double_sum (f : Fin 32 → ℕ) :
    walshDot f = ∑ u : Fin 16, ∑ v : Fin 16, f (inl32 u) * f (inr32 v) * dot4 u v := by
  dsimp [walshDot, bitSumA, bitSumB, dot4]
  trans ∑ b : Fin 4, ∑ u : Fin 16, ∑ v : Fin 16,
      (if Nat.testBit u.1 b.1 then f (inl32 u) else 0) *
      (if Nat.testBit v.1 b.1 then f (inr32 v) else 0)
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hu : Nat.testBit u.1 b.1 <;> by_cases hv : Nat.testBit v.1 b.1 <;> simp [hu, hv]

private lemma dot4Nat_step_bool :
    all16 (fun u => all16 (fun v =>
      Nat.beq (dot4Nat (powL1Tree 1 u) (powR1Tree 1 v) % 2) (dot4Nat u v % 2))) = true := by
  decide

private lemma dot4Nat_step (u v : Fin 16) :
    dot4Nat (powL1Tree 1 u.1) (powR1Tree 1 v.1) % 2 = dot4Nat u.1 v.1 % 2 :=
  Nat.beq_eq.mp ((all16_eq_true_iff _).mp
    ((all16_eq_true_iff _).mp dot4Nat_step_bool u) v)

private lemma dot4Nat_powLR_aux :
    ∀ (m : ℕ) (u v : Fin 16),
      dot4Nat (powL1Tree (m % 15) u.1) (powR1Tree (m % 15) v.1) % 2 = dot4Nat u.1 v.1 % 2
  | 0, u, v => by rw [Nat.zero_mod, powL1Tree_zero u, powR1Tree_zero v]
  | m + 1, u, v => by
    let km : Fin 15 := ⟨m % 15, Nat.mod_lt _ (by omega)⟩
    have hm1 : (m + 1) % 15 = (km.1 + 1) % 15 := by dsimp [km]; omega
    rw [hm1, powL1Tree_step km u, powR1Tree_step km v,
      dot4Nat_step ⟨powL1Tree km.1 u.1, powL1Tree_lt16 km u⟩
        ⟨powR1Tree km.1 v.1, powR1Tree_lt16 km v⟩]
    exact dot4Nat_powLR_aux m u v

private lemma dot4_powLR_mod2 (k : Fin 15) (u v : Fin 16) :
    dot4 ⟨powL1Tree k.1 u.1, powL1Tree_lt16 k u⟩ ⟨powR1Tree k.1 v.1, powR1Tree_lt16 k v⟩ % 2 =
      dot4 u v % 2 := by
  rw [dot4_eq_dot4Nat, dot4_eq_dot4Nat]
  dsimp
  have h := dot4Nat_powLR_aux k.1 u v
  rwa [Nat.mod_eq_of_lt k.2] at h

private lemma shift_xor_bit_bool :
    all16 (fun x => all16 (fun a =>
      Nat.beq ((x ^^^ a) &&& 1) (((x &&& 1) + (a &&& 1)) % 2) &&
      Nat.beq (((x ^^^ a) >>> 1) &&& 1) ((((x >>> 1) &&& 1) + ((a >>> 1) &&& 1)) % 2) &&
      Nat.beq (((x ^^^ a) >>> 2) &&& 1) ((((x >>> 2) &&& 1) + ((a >>> 2) &&& 1)) % 2) &&
      Nat.beq (((x ^^^ a) >>> 3) &&& 1) ((((x >>> 3) &&& 1) + ((a >>> 3) &&& 1)) % 2))) =
      true := by decide

private lemma dot4_xor_mod2 (x a w : Fin 16) :
    dot4 ⟨x.1 ^^^ a.1, Nat.xor_lt_two_pow (n := 4) x.2 a.2⟩ w % 2 =
      (dot4 x w + dot4 a w) % 2 := by
  rw [dot4_eq_dot4Nat, dot4_eq_dot4Nat, dot4_eq_dot4Nat]
  dsimp [dot4Nat]
  have hb := (all16_eq_true_iff _).mp ((all16_eq_true_iff _).mp shift_xor_bit_bool x) a
  simp only [Bool.and_eq_true, Nat.beq_eq] at hb
  rcases hb with ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩
  rw [hb0, hb1, hb2, hb3]
  have m0 : (((x.1 &&& 1) + (a.1 &&& 1)) % 2 * (w.1 &&& 1)) % 2 =
      ((x.1 &&& 1) * (w.1 &&& 1) + (a.1 &&& 1) * (w.1 &&& 1)) % 2 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
  have m1 : ((((x.1 >>> 1) &&& 1) + ((a.1 >>> 1) &&& 1)) % 2 * ((w.1 >>> 1) &&& 1)) % 2 =
      (((x.1 >>> 1) &&& 1) * ((w.1 >>> 1) &&& 1) + ((a.1 >>> 1) &&& 1) * ((w.1 >>> 1) &&& 1)) % 2 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
  have m2 : ((((x.1 >>> 2) &&& 1) + ((a.1 >>> 2) &&& 1)) % 2 * ((w.1 >>> 2) &&& 1)) % 2 =
      (((x.1 >>> 2) &&& 1) * ((w.1 >>> 2) &&& 1) + ((a.1 >>> 2) &&& 1) * ((w.1 >>> 2) &&& 1)) % 2 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
  have m3 : ((((x.1 >>> 3) &&& 1) + ((a.1 >>> 3) &&& 1)) % 2 * ((w.1 >>> 3) &&& 1)) % 2 =
      (((x.1 >>> 3) &&& 1) * ((w.1 >>> 3) &&& 1) + ((a.1 >>> 3) &&& 1) * ((w.1 >>> 3) &&& 1)) % 2 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
  omega

/-- `AGL_1(𝔽_{16})` is an automorphism group of Giraud's `32`-part Walsh–Hadamard hypergraph. -/
theorem isGiraudVec_actVec (g : Fin 15 × Fin 16) (f : Fin 32 → ℕ) :
    isGiraudVec (actVec g f) = isGiraudVec f := by
  have hcA : cntA (actVec g f) = cntA f := by
    dsimp [cntA, actVec]
    refine Finset.sum_bij (fun u _ => permA (invG g) u)
      (fun _ _ => Finset.mem_univ _)
      (fun u₁ _ u₂ _ h => by
        have := congrArg (permA g) h
        rwa [permA_invG_right, permA_invG_right] at this)
      (fun u _ => ⟨permA g u, Finset.mem_univ _, permA_invG_left g u⟩)
      (fun u _ => by rw [aglActIdx_inl32])
  have hcB : cntB (actVec g f) = cntB f := by
    dsimp [cntB, actVec]
    refine Finset.sum_bij (fun v _ => permB (invG g) v)
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ _ v₂ _ h => by
        have := congrArg (permB g) h
        rwa [permB_invG_right, permB_invG_right] at this)
      (fun v _ => ⟨permB g v, Finset.mem_univ _, permB_invG_left g v⟩)
      (fun v _ => by rw [aglActIdx_inr32])
  by_cases h22 : cntA f = 2 ∧ cntB f = 2
  · have hwd_mod : walshDot (actVec g f) % 2 = walshDot f % 2 := by
      let h := invG g
      have hreidx : walshDot (actVec g f) =
          ∑ u' : Fin 16, ∑ v' : Fin 16,
            f (inl32 u') * f (inr32 v') * dot4 (permA g u') (permB g v') := by
        rw [walshDot_eq_double_sum]
        refine Finset.sum_bij (fun u _ => permA h u)
          (fun _ _ => Finset.mem_univ _)
          (fun u₁ _ u₂ _ hEq => by
            have := congrArg (permA g) hEq
            rwa [permA_invG_right, permA_invG_right] at this)
          (fun u' _ => ⟨permA g u', Finset.mem_univ _, permA_invG_left g u'⟩)
          (fun u _ => ?_)
        refine Finset.sum_bij (fun v _ => permB h v)
          (fun _ _ => Finset.mem_univ _)
          (fun v₁ _ v₂ _ hEq => by
            have := congrArg (permB g) hEq
            rwa [permB_invG_right, permB_invG_right] at this)
          (fun v' _ => ⟨permB g v', Finset.mem_univ _, permB_invG_left g v'⟩)
          (fun v _ => ?_)
        dsimp [actVec, h]
        rw [aglActIdx_inl32, aglActIdx_inr32, permA_invG_right, permB_invG_right]
      have hpt_mod : ∀ u' v' : Fin 16,
          (f (inl32 u') * f (inr32 v') * dot4 (permA g u') (permB g v')) % 2 =
            (f (inl32 u') * f (inr32 v') * dot4 u' v' +
             f (inl32 u') * (f (inr32 v') * dot4 g.2 (permB g v'))) % 2 := by
        intro u' v'
        have hd : dot4 (permA g u') (permB g v') % 2 =
            (dot4 u' v' + dot4 g.2 (permB g v')) % 2 := by
          dsimp [permA, permB]
          rw [dot4_xor_mod2 ⟨powL1Tree g.1.1 u'.1, powL1Tree_lt16 g.1 u'⟩ g.2
            ⟨powR1Tree g.1.1 v'.1, powR1Tree_lt16 g.1 v'⟩]
          rw [Nat.add_mod, dot4_powLR_mod2 g.1 u' v', ← Nat.add_mod]
        have hmul_eq : f (inl32 u') * f (inr32 v') * dot4 u' v' +
            f (inl32 u') * (f (inr32 v') * dot4 g.2 (permB g v')) =
            (f (inl32 u') * f (inr32 v')) * (dot4 u' v' + dot4 g.2 (permB g v')) := by ring
        rw [hmul_eq, Nat.mul_mod, hd, ← Nat.mul_mod]
      rw [hreidx, Finset.sum_nat_mod]
      have hcongr : ∑ u' : Fin 16,
          (∑ v' : Fin 16, f (inl32 u') * f (inr32 v') * dot4 (permA g u') (permB g v')) % 2 =
          ∑ u' : Fin 16,
          (∑ v' : Fin 16, (f (inl32 u') * f (inr32 v') * dot4 u' v' +
            f (inl32 u') * (f (inr32 v') * dot4 g.2 (permB g v')))) % 2 := by
        refine Finset.sum_congr rfl (fun u' _ => ?_)
        rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun v' _ => hpt_mod u' v'),
          ← Finset.sum_nat_mod]
      rw [hcongr, ← Finset.sum_nat_mod]
      have hsplit : (∑ u' : Fin 16, ∑ v' : Fin 16,
          (f (inl32 u') * f (inr32 v') * dot4 u' v' +
            f (inl32 u') * (f (inr32 v') * dot4 g.2 (permB g v')))) =
          walshDot f + cntA f * ∑ v' : Fin 16, f (inr32 v') * dot4 g.2 (permB g v') := by
        rw [walshDot_eq_double_sum]
        trans (∑ u' : Fin 16, ∑ v' : Fin 16, f (inl32 u') * f (inr32 v') * dot4 u' v') +
            ∑ u' : Fin 16, ∑ v' : Fin 16,
              f (inl32 u') * (f (inr32 v') * dot4 g.2 (permB g v'))
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun u' _ => Finset.sum_add_distrib)
        · apply congrArg ((∑ u' : Fin 16, ∑ v' : Fin 16, f (inl32 u') * f (inr32 v') * dot4 u' v') + ·)
          dsimp [cntA]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun u' _ => (Finset.mul_sum _ _ _).symm)
      rw [hsplit, h22.1]
      omega
    rw [isGiraudVec_def, isGiraudVec_def, hcA, hcB, hwd_mod]
  · rw [isGiraudVec_def, isGiraudVec_def, hcA, hcB]
    have hfalse : (Nat.beq (cntA f) 2 && Nat.beq (cntB f) 2) = false := by
      apply Bool.eq_false_iff.mpr
      intro htr
      rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at htr
      exact h22 htr
    rw [hfalse, Bool.false_and, Bool.false_and]

/-- Convert a multiset list `ms : List (Fin 32)` to its occupation vector `Fin 32 → ℕ`. -/
def msToVec (ms : List (Fin 32)) : Fin 32 → ℕ :=
  fun i => ms.count i

private lemma msToVec_cons (a : Fin 32) (as : List (Fin 32)) :
    msToVec (a :: as) = Function.update (msToVec as) a (msToVec as a + 1) := by
  ext i
  by_cases hia : i = a
  · subst hia; simp [msToVec, List.count_cons_self]
  · rw [Function.update_of_ne hia]
    exact List.count_cons_of_ne (Ne.symm hia)

lemma msToVec_map_aglActIdx (g : Fin 15 × Fin 16) (ms : List (Fin 32)) :
    msToVec (ms.map (aglActIdx g)) = actVec g (msToVec ms) := by
  ext i
  dsimp [msToVec, actVec]
  conv_lhs => rw [← aglActIdx_invG_right g i]
  exact List.count_map_of_injective ms (aglActIdx g) (aglActIdx_injective g) _

lemma sum_msToVec (ms : List (Fin 32)) :
    ∑ i : Fin 32, msToVec ms i = ms.length := by
  induction ms with
  | nil => simp [msToVec]
  | cons a as ih =>
    rw [msToVec_cons]
    have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 32)) (msToVec as)
      (Finset.mem_univ a)
    have htot' := Finset.add_sum_erase (Finset.univ : Finset (Fin 32))
      (Function.update (msToVec as) a (msToVec as a + 1)) (Finset.mem_univ a)
    have her : ∑ i ∈ Finset.univ.erase a,
        Function.update (msToVec as) a (msToVec as a + 1) i =
        ∑ i ∈ Finset.univ.erase a, msToVec as i := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    rw [Function.update_self, her] at htot'
    simp only [List.length_cons]
    omega

/-- Octal slot weight `8^i = 1 <<< (3 * i)`. -/
def octSlot (i : ℕ) : ℕ := 1 <<< (3 * i)

lemma octSlot_eq_pow8 (i : ℕ) : octSlot i = 8 ^ i := by
  dsimp [octSlot]
  rw [Nat.shiftLeft_eq, one_mul, show (8 : ℕ) = 2 ^ 3 by norm_num, ← Nat.pow_mul]

/-- Carry-free base-`8` multiset code `∑_{x ∈ L} 8^x` for lists of length `< 8`. -/
def octCodeList : List ℕ → ℕ
  | [] => 0
  | x :: xs => octSlot x + octCodeList xs

/-- Base-`8` encoding of an occupation vector `f : Fin 32 → ℕ`. -/
def octCodeVec (f : Fin 32 → ℕ) : ℕ :=
  ∑ i : Fin 32, f i * 8 ^ i.1

lemma octCodeList_map_val (ms : List (Fin 32)) :
    octCodeList (ms.map Fin.val) = octCodeVec (msToVec ms) := by
  induction ms with
  | nil => simp [octCodeList, octCodeVec, msToVec]
  | cons a as ih =>
    simp only [List.map_cons, octCodeList]
    rw [ih, octSlot_eq_pow8, msToVec_cons]
    have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 32))
      (fun i => msToVec as i * 8 ^ i.1) (Finset.mem_univ a)
    have htot' := Finset.add_sum_erase (Finset.univ : Finset (Fin 32))
      (fun i => Function.update (msToVec as) a (msToVec as a + 1) i * 8 ^ i.1)
      (Finset.mem_univ a)
    have her : ∑ i ∈ Finset.univ.erase a,
        Function.update (msToVec as) a (msToVec as a + 1) i * 8 ^ i.1 =
        ∑ i ∈ Finset.univ.erase a, msToVec as i * 8 ^ i.1 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [Function.update_self, her] at htot'
    change 8 ^ a.1 + ∑ i : Fin 32, msToVec as i * 8 ^ i.1 =
      ∑ i : Fin 32, Function.update (msToVec as) a (msToVec as a + 1) i * 8 ^ i.1
    have hadd : (msToVec as a + 1) * 8 ^ a.1 = 8 ^ a.1 + msToVec as a * 8 ^ a.1 := by ring
    omega

private def prefixOct : (m : ℕ) → m ≤ 32 → (Fin 32 → ℕ) → ℕ
  | 0, _, _ => 0
  | m + 1, hm, f => prefixOct m (by omega) f + f ⟨m, hm⟩ * 8 ^ m

private lemma prefixOct_lt (m : ℕ) (hm : m ≤ 32) {f : Fin 32 → ℕ}
    (hf : ∀ i : Fin 32, f i < 8) :
    prefixOct m hm f < 8 ^ m := by
  induction m with
  | zero => simp [prefixOct]
  | succ m ih =>
    dsimp [prefixOct]
    have hlt1 := ih (by omega)
    have hlt2 := hf ⟨m, hm⟩
    rw [Nat.pow_succ]
    nlinarith

private lemma prefixOct_eq_sum (m : ℕ) (hm : m ≤ 32) (f : Fin 32 → ℕ) :
    prefixOct m hm f = ∑ i : Fin m, f ⟨i.1, by omega⟩ * 8 ^ i.1 := by
  induction m with
  | zero => simp [prefixOct]
  | succ m ih =>
    dsimp [prefixOct]
    rw [Fin.sum_univ_castSucc, ih (by omega)]
    rfl

private lemma prefixOct_injective (m : ℕ) (hm : m ≤ 32) {f₁ f₂ : Fin 32 → ℕ}
    (hf₁ : ∀ i : Fin 32, f₁ i < 8) (hf₂ : ∀ i : Fin 32, f₂ i < 8)
    (hEq : prefixOct m hm f₁ = prefixOct m hm f₂) :
    ∀ k (hk : k < m), f₁ ⟨k, by omega⟩ = f₂ ⟨k, by omega⟩ := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    dsimp [prefixOct] at hEq
    have hr₁ := prefixOct_lt m (by omega) hf₁
    have hr₂ := prefixOct_lt m (by omega) hf₂
    have hd : f₁ ⟨m, hm⟩ = f₂ ⟨m, hm⟩ := by nlinarith
    have hpre : prefixOct m (by omega) f₁ = prefixOct m (by omega) f₂ := by
      rw [hd] at hEq; omega
    intro k hk
    by_cases hkm : k = m
    · subst hkm; exact hd
    · exact ih (by omega) hpre k (by omega)

/-- Exact characterization of `octCodeVec` for occupation vectors bounded by `< 8`. -/
lemma octCodeVec_eq_iff {f₁ f₂ : Fin 32 → ℕ}
    (hf₁ : ∀ i : Fin 32, f₁ i < 8) (hf₂ : ∀ i : Fin 32, f₂ i < 8) :
    octCodeVec f₁ = octCodeVec f₂ ↔ f₁ = f₂ := by
  constructor
  · intro h
    have hpre : prefixOct 32 (le_refl 32) f₁ = prefixOct 32 (le_refl 32) f₂ := by
      rw [prefixOct_eq_sum, prefixOct_eq_sum]; exact h
    ext i
    exact prefixOct_injective 32 (le_refl 32) hf₁ hf₂ hpre i.1 i.2
  · intro h; rw [h]

lemma octCodeVec_faceVec {f : Fin 32 → ℕ} {j : Fin 32} (hj : 1 ≤ f j) :
    octCodeVec (faceVec f j) = octCodeVec f - octSlot j.1 := by
  rw [octSlot_eq_pow8]
  dsimp [octCodeVec, faceVec]
  have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 32))
    (fun i => f i * 8 ^ i.1) (Finset.mem_univ j)
  have htot' := Finset.add_sum_erase (Finset.univ : Finset (Fin 32))
    (fun i => Function.update f j (f j - 1) i * 8 ^ i.1) (Finset.mem_univ j)
  have her : ∑ i ∈ Finset.univ.erase j, Function.update f j (f j - 1) i * 8 ^ i.1 =
      ∑ i ∈ Finset.univ.erase j, f i * 8 ^ i.1 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [Function.update_self, her] at htot'
  have hsub : (f j - 1) * 8 ^ j.1 + 8 ^ j.1 = f j * 8 ^ j.1 := by
    calc (f j - 1) * 8 ^ j.1 + 8 ^ j.1
        = ((f j - 1) + 1) * 8 ^ j.1 := by ring
      _ = f j * 8 ^ j.1 := by rw [Nat.sub_add_cancel hj]
  omega

/-- Structural list sum on `List ℕ` (WHNF-transparent). -/
def sumNatList : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + sumNatList xs

/-- Structural `flatMap` on `List` (WHNF-transparent, avoiding `Array` `flatMapTR`). -/
def flatMapList {α β : Type*} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ flatMapList f xs

lemma mem_flatMapList {α β : Type*} {f : α → List β} {L : List α} {y : β} :
    y ∈ flatMapList f L ↔ ∃ x ∈ L, y ∈ f x := by
  induction L with
  | nil => simp [flatMapList]
  | cons a as ih =>
    dsimp [flatMapList]
    rw [List.mem_append, ih]
    constructor
    · rintro (hy | ⟨x, hx, hy⟩)
      · exact ⟨a, List.mem_cons_self, hy⟩
      · exact ⟨x, List.mem_cons_of_mem a hx, hy⟩
    · rintro ⟨x, hx, hy⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Or.inl hy
      · exact Or.inr ⟨x, hmem, hy⟩

/-- Remove the first occurrence of `j : ℕ` from `ms : List ℕ`. -/
def eraseOneNat (j : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => cond (Nat.beq x j) xs (x :: eraseOneNat j xs)

/-- Remove the first occurrence of `j : Fin 32` from `ms : List (Fin 32)`. -/
def eraseOne (j : Fin 32) : List (Fin 32) → List (Fin 32)
  | [] => []
  | x :: xs => if x = j then xs else x :: eraseOne j xs

lemma map_val_eraseOne (j : Fin 32) (ms : List (Fin 32)) :
    (eraseOne j ms).map Fin.val = eraseOneNat j.1 (ms.map Fin.val) := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxj : x = j
    · subst hxj
      simp [eraseOne, eraseOneNat]
    · have hbeq : Nat.beq x.1 j.1 = false :=
        Bool.eq_false_iff.mpr (fun h => hxj (Fin.ext (Nat.beq_eq.mp h)))
      simp [eraseOne, eraseOneNat, hxj, hbeq, ih]

lemma length_eraseOne {j : Fin 32} {ms : List (Fin 32)} (hj : j ∈ ms) :
    (eraseOne j ms).length = ms.length - 1 := by
  induction ms with
  | nil => cases hj
  | cons x xs ih =>
    by_cases hxj : x = j
    · subst hxj; simp [eraseOne]
    · simp only [eraseOne, hxj, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact False.elim (hxj rfl)
      · have := ih hmem
        have hpos : 1 ≤ xs.length := List.length_pos_of_mem hmem
        omega

lemma msToVec_eraseOne {ms : List (Fin 32)} {j : Fin 32} (hj : j ∈ ms) :
    msToVec (eraseOne j ms) = faceVec (msToVec ms) j := by
  induction ms with
  | nil => cases hj
  | cons x xs ih =>
    by_cases hxj : x = j
    · subst hxj
      simp only [eraseOne, ↓reduceIte]
      ext i
      rw [msToVec_cons]
      dsimp [faceVec]
      by_cases hix : i = x
      · subst hix; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hix]
    · simp only [eraseOne, hxj, ↓reduceIte]
      have hj_xs : j ∈ xs := by
        rcases List.mem_cons.mp hj with rfl | hmem
        · exact False.elim (hxj rfl)
        · exact hmem
      rw [msToVec_cons, msToVec_cons, ih hj_xs]
      ext i
      dsimp [faceVec]
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self, Function.update_of_ne (Ne.symm hxj),
          Function.update_self, Function.update_of_ne (Ne.symm hxj)]
      · rw [Function.update_of_ne hij]
        by_cases hix : i = x
        · subst hix; rw [Function.update_self, Function.update_self, Function.update_of_ne hxj]
        · rw [Function.update_of_ne hix, Function.update_of_ne hix, Function.update_of_ne hij]

/-- Fast pure-`ℕ` Giraud predicate helpers. -/
def isGiraud1CA (p : ℕ) : ℕ := cond (Nat.ble p 15) 1 0
def isGiraud1CB (p : ℕ) : ℕ := cond (Nat.ble p 15) 0 1
def bitA (b p : ℕ) : ℕ := cond (Nat.ble p 15) ((p >>> b) &&& 1) 0
def bitB (b p : ℕ) : ℕ := cond (Nat.ble p 15) 0 (((p - 16) >>> b) &&& 1)

def isGiraudList (L : List ℕ) : Bool :=
  let ca := sumNatList (L.map isGiraud1CA)
  let cb := sumNatList (L.map isGiraud1CB)
  let wd :=
    sumNatList (L.map (bitA 0)) * sumNatList (L.map (bitB 0)) +
    sumNatList (L.map (bitA 1)) * sumNatList (L.map (bitB 1)) +
    sumNatList (L.map (bitA 2)) * sumNatList (L.map (bitB 2)) +
    sumNatList (L.map (bitA 3)) * sumNatList (L.map (bitB 3))
  (Nat.beq ca 3 && Nat.beq cb 1) ||
  (Nat.beq ca 1 && Nat.beq cb 3) ||
  (Nat.beq ca 2 && Nat.beq cb 2 && Nat.beq (wd % 2) 1)

private lemma cntA_eq_sumNatList (L : List (Fin 32)) :
    cntA (msToVec L) = sumNatList ((L.map Fin.val).map isGiraud1CA) := by
  induction L with
  | nil => simp [cntA, msToVec, sumNatList]
  | cons p ps ih =>
    simp only [List.map_cons, sumNatList, isGiraud1CA]
    by_cases hp : p.1 < 16
    · have hp_eq : p = inl32 ⟨p.1, hp⟩ := Fin.ext rfl
      have hb : Nat.ble p.1 15 = true := Nat.ble_eq.mpr (by omega)
      simp only [hb, Bool.cond_true]
      have hcnt : cntA (msToVec (p :: ps)) = 1 + cntA (msToVec ps) := by
        dsimp [cntA, msToVec]
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
          (fun u => (p :: ps).count (inl32 u)) (Finset.mem_univ ⟨p.1, hp⟩)
        have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
          (fun u => ps.count (inl32 u)) (Finset.mem_univ ⟨p.1, hp⟩)
        have her : ∑ u ∈ Finset.univ.erase ⟨p.1, hp⟩, (p :: ps).count (inl32 u) =
            ∑ u ∈ Finset.univ.erase ⟨p.1, hp⟩, ps.count (inl32 u) := by
          refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [List.count_cons_of_ne]
          intro hEq; exact (Finset.mem_erase.mp hu).1 (inl32_injective (hEq.symm.trans hp_eq))
        rw [← hp_eq, List.count_cons_self] at h1
        rw [← hp_eq] at h2
        omega
      rw [hcnt, ih]
    · have hb : Nat.ble p.1 15 = false := by
        apply Bool.eq_false_iff.mpr; intro htr; have := Nat.ble_eq.mp htr; omega
      simp only [hb, Bool.cond_false, zero_add]
      rw [← ih]
      dsimp [cntA, msToVec]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [List.count_cons_of_ne]; intro hEq; exact hp (hEq ▸ u.2)

private lemma cntB_eq_sumNatList (L : List (Fin 32)) :
    cntB (msToVec L) = sumNatList ((L.map Fin.val).map isGiraud1CB) := by
  have hpart : ∀ M : List (Fin 32),
      sumNatList ((M.map Fin.val).map isGiraud1CA) +
        sumNatList ((M.map Fin.val).map isGiraud1CB) = M.length := by
    intro M
    induction M with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.length_cons, sumNatList, isGiraud1CA, isGiraud1CB]
      cases Nat.ble p.1 15 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  have htot := cntA_add_cntB (msToVec L)
  rw [sum_msToVec, cntA_eq_sumNatList] at htot
  have hL := hpart L
  omega

private lemma bitSumA_eq_sumNatList (L : List (Fin 32)) (b : Fin 4) :
    bitSumA (msToVec L) b = sumNatList ((L.map Fin.val).map (bitA b.1)) := by
  induction L with
  | nil => simp [bitSumA, msToVec, sumNatList]
  | cons p ps ih =>
    simp only [List.map_cons, sumNatList, bitA]
    by_cases hp : p.1 < 16
    · have hp_eq : p = inl32 ⟨p.1, hp⟩ := Fin.ext rfl
      have hb : Nat.ble p.1 15 = true := Nat.ble_eq.mpr (by omega)
      simp only [hb, Bool.cond_true]
      rw [testBit_eq_one_iff, ← ih]
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
        (fun u => if Nat.testBit u.1 b.1 then (p :: ps).count (inl32 u) else 0)
        (Finset.mem_univ ⟨p.1, hp⟩)
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
        (fun u => if Nat.testBit u.1 b.1 then ps.count (inl32 u) else 0)
        (Finset.mem_univ ⟨p.1, hp⟩)
      have her : ∑ u ∈ Finset.univ.erase ⟨p.1, hp⟩,
          (if Nat.testBit u.1 b.1 then (p :: ps).count (inl32 u) else 0) =
          ∑ u ∈ Finset.univ.erase ⟨p.1, hp⟩,
          (if Nat.testBit u.1 b.1 then ps.count (inl32 u) else 0) := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [List.count_cons_of_ne]
        intro hEq; exact (Finset.mem_erase.mp hu).1 (inl32_injective (hEq.symm.trans hp_eq))
      change _ + _ = bitSumA (msToVec (p :: ps)) b at h1
      change _ + _ = bitSumA (msToVec ps) b at h2
      rw [← hp_eq, List.count_cons_self] at h1
      rw [← hp_eq] at h2
      by_cases hbit : Nat.testBit p.1 b.1 <;> simp [hbit] at h1 h2 ⊢ <;> omega
    · have hb : Nat.ble p.1 15 = false := by
        apply Bool.eq_false_iff.mpr; intro htr; have := Nat.ble_eq.mp htr; omega
      simp only [hb, Bool.cond_false, zero_add]
      rw [← ih]
      dsimp [bitSumA, msToVec]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [List.count_cons_of_ne]; intro hEq; exact hp (hEq ▸ u.2)

private lemma bitSumB_eq_sumNatList (L : List (Fin 32)) (b : Fin 4) :
    bitSumB (msToVec L) b = sumNatList ((L.map Fin.val).map (bitB b.1)) := by
  induction L with
  | nil => simp [bitSumB, msToVec, sumNatList]
  | cons p ps ih =>
    simp only [List.map_cons, sumNatList, bitB]
    by_cases hp : 16 ≤ p.1
    · have hp_lt : p.1 - 16 < 16 := by omega
      have hp_eq : p = inr32 ⟨p.1 - 16, hp_lt⟩ := Fin.ext (by dsimp [inr32]; omega)
      have hb : Nat.ble p.1 15 = false := by
        apply Bool.eq_false_iff.mpr; intro htr; have := Nat.ble_eq.mp htr; omega
      simp only [hb, Bool.cond_false]
      rw [testBit_eq_one_iff, ← ih]
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
        (fun v => if Nat.testBit v.1 b.1 then (p :: ps).count (inr32 v) else 0)
        (Finset.mem_univ ⟨p.1 - 16, hp_lt⟩)
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin 16))
        (fun v => if Nat.testBit v.1 b.1 then ps.count (inr32 v) else 0)
        (Finset.mem_univ ⟨p.1 - 16, hp_lt⟩)
      have her : ∑ v ∈ Finset.univ.erase ⟨p.1 - 16, hp_lt⟩,
          (if Nat.testBit v.1 b.1 then (p :: ps).count (inr32 v) else 0) =
          ∑ v ∈ Finset.univ.erase ⟨p.1 - 16, hp_lt⟩,
          (if Nat.testBit v.1 b.1 then ps.count (inr32 v) else 0) := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        rw [List.count_cons_of_ne]
        intro hEq; exact (Finset.mem_erase.mp hv).1 (inr32_injective (hEq.symm.trans hp_eq))
      change _ + _ = bitSumB (msToVec (p :: ps)) b at h1
      change _ + _ = bitSumB (msToVec ps) b at h2
      rw [← hp_eq, List.count_cons_self] at h1
      rw [← hp_eq] at h2
      by_cases hbit : Nat.testBit (p.1 - 16) b.1 <;> simp [hbit] at h1 h2 ⊢ <;> omega
    · have hb : Nat.ble p.1 15 = true := Nat.ble_eq.mpr (by omega)
      simp only [hb, Bool.cond_true, zero_add]
      rw [← ih]
      dsimp [bitSumB, msToVec]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [List.count_cons_of_ne]
      intro hEq; have : 16 ≤ p.1 := by rw [hEq]; dsimp [inr32]; omega
      exact hp this

lemma isGiraudList_map_val (L : List (Fin 32)) :
    isGiraudList (L.map Fin.val) = isGiraudVec (msToVec L) := by
  have hbA0 : bitSumA (msToVec L) 0 = sumNatList ((L.map Fin.val).map (bitA 0)) :=
    bitSumA_eq_sumNatList L 0
  have hbA1 : bitSumA (msToVec L) 1 = sumNatList ((L.map Fin.val).map (bitA 1)) :=
    bitSumA_eq_sumNatList L 1
  have hbA2 : bitSumA (msToVec L) 2 = sumNatList ((L.map Fin.val).map (bitA 2)) :=
    bitSumA_eq_sumNatList L 2
  have hbA3 : bitSumA (msToVec L) 3 = sumNatList ((L.map Fin.val).map (bitA 3)) :=
    bitSumA_eq_sumNatList L 3
  have hbB0 : bitSumB (msToVec L) 0 = sumNatList ((L.map Fin.val).map (bitB 0)) :=
    bitSumB_eq_sumNatList L 0
  have hbB1 : bitSumB (msToVec L) 1 = sumNatList ((L.map Fin.val).map (bitB 1)) :=
    bitSumB_eq_sumNatList L 1
  have hbB2 : bitSumB (msToVec L) 2 = sumNatList ((L.map Fin.val).map (bitB 2)) :=
    bitSumB_eq_sumNatList L 2
  have hbB3 : bitSumB (msToVec L) 3 = sumNatList ((L.map Fin.val).map (bitB 3)) :=
    bitSumB_eq_sumNatList L 3
  have hwd :
      sumNatList ((L.map Fin.val).map (bitA 0)) * sumNatList ((L.map Fin.val).map (bitB 0)) +
      sumNatList ((L.map Fin.val).map (bitA 1)) * sumNatList ((L.map Fin.val).map (bitB 1)) +
      sumNatList ((L.map Fin.val).map (bitA 2)) * sumNatList ((L.map Fin.val).map (bitB 2)) +
      sumNatList ((L.map Fin.val).map (bitA 3)) * sumNatList ((L.map Fin.val).map (bitB 3)) =
      walshDot (msToVec L) := by
    dsimp [walshDot]
    rw [Fin.sum_univ_four, hbA0, hbA1, hbA2, hbA3, hbB0, hbB1, hbB2, hbB3]
  unfold isGiraudList
  rw [isGiraudVec_def, ← cntA_eq_sumNatList, ← cntB_eq_sumNatList, hwd]

/-- Pure-`ℕ` template generator shapes on `0..31` for `k = 5` with `w(i₀) = 1`. -/
inductive TemplateShapeNat where
  | s41 (a i₀ : ℕ)
  | s311 (a b i₀ : ℕ)
  | s221 (a b i₀ : ℕ)
  | s2111 (a b c i₀ : ℕ)
  | s11111 (a b c d i₀ : ℕ)
  deriving DecidableEq

def TemplateShapeNat.toMS : TemplateShapeNat → List ℕ
  | .s41 a i₀ => [a, a, a, a, i₀]
  | .s311 a b i₀ => [a, a, a, b, i₀]
  | .s221 a b i₀ => [a, a, b, b, i₀]
  | .s2111 a b c i₀ => [a, a, b, c, i₀]
  | .s11111 a b c d i₀ => [a, b, c, d, i₀]

def TemplateShapeNat.i₀ : TemplateShapeNat → ℕ
  | .s41 _ i₀ => i₀
  | .s311 _ _ i₀ => i₀
  | .s221 _ _ i₀ => i₀
  | .s2111 _ _ _ i₀ => i₀
  | .s11111 _ _ _ _ i₀ => i₀

def TemplateShapeNat.activeParts : TemplateShapeNat → List ℕ
  | .s41 a _ => [a]
  | .s311 a b _ => [a, b]
  | .s221 a b _ => [a, b]
  | .s2111 a b c _ => [a, b, c]
  | .s11111 a b c d _ => [a, b, c, d]

def TemplateShapeNat.allParts (s : TemplateShapeNat) : List ℕ :=
  s.activeParts ++ [s.i₀]

def TemplateShapeNat.tag : TemplateShapeNat → ℕ
  | .s41 _ _ => 0
  | .s311 _ _ _ => 1
  | .s221 _ _ _ => 2
  | .s2111 _ _ _ _ => 3
  | .s11111 _ _ _ _ _ => 4

def TemplateShapeNat.polyTerm (q : ℕ) : TemplateShapeNat → ℕ
  | .s41 _ _ => Nat.choose q 4
  | .s311 _ _ _ => q * Nat.choose q 3
  | .s221 _ _ _ => (Nat.choose q 2) ^ 2
  | .s2111 _ _ _ _ => q ^ 2 * Nat.choose q 2
  | .s11111 _ _ _ _ _ => q ^ 4

/-- Stabilizer count `|{g ∈ AGL_1(𝔽_{16}) : g · w = w}|` of `s : TemplateShapeNat`. -/
def stabCountOct (s : TemplateShapeNat) : ℕ :=
  let w := s.toMS
  let c0 := octCodeList w
  sum15 (fun k => sum16 (fun a =>
    cond (Nat.beq (octCodeList (w.map (aglActFast k a))) c0) 1 0))

/-- Orbit length `240 / stabCountOct s` of `s : TemplateShapeNat`. -/
def orbLenOct (s : TemplateShapeNat) : ℕ :=
  240 / stabCountOct s

def insDedupNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
      cond (Nat.ble y x)
        (cond (Nat.beq x y) (y :: ys) (y :: insDedupNat x ys))
        (x :: y :: ys)

def dedupNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insDedupNat x (dedupNatList xs)

def mapSndNat : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => p.2 :: mapSndNat ps

def witnessedFaceCodes : List ℕ → List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | j :: js, (kf, af) :: ws, w =>
      cond (Nat.ble kf 14 && Nat.ble af 15)
        ((j, octCodeList ((eraseOneNat j w).map (aglActFast kf af))) :: witnessedFaceCodes js ws w)
        []
  | _, _, _ => []

def localWitnessFaceCanons (p : TemplateShapeNat × List (ℕ × ℕ)) : List ℕ :=
  dedupNatList (mapSndNat (witnessedFaceCodes p.1.activeParts p.2 p.1.toMS))

def mergeNat : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | fuel + 1, x :: xs, y :: ys =>
      cond (Nat.ble x y) (x :: mergeNat fuel xs (y :: ys)) (y :: mergeNat fuel (x :: xs) ys)

def splitAlt : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
      let p := splitAlt rest
      (x :: p.1, y :: p.2)

def mergeSortNat : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, a :: b :: rest =>
      let p := splitAlt (a :: b :: rest)
      mergeNat 256 (mergeSortNat fuel p.1) (mergeSortNat fuel p.2)

def isStrictlyIncNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => Nat.ble (x + 1) y && isStrictlyIncNat (y :: rest)

def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

def nodupAndLt32 : List ℕ → Bool
  | [] => true
  | x :: xs => Nat.ble x 31 && !(memNat x xs) && nodupAndLt32 xs

def checkFaceMatch (sameWAndI0 : Bool) (j1_g f1_code : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (j2, f2_code) :: rest =>
      (!(Nat.beq f1_code f2_code) || (sameWAndI0 && Nat.beq j1_g j2)) &&
      checkFaceMatch sameWAndI0 j1_g f1_code rest

/-- Kernel-decidable validity check for a certified orbit generator `(s, ws)`. -/
def validSingleCert (p : TemplateShapeNat × List (ℕ × ℕ)) : Bool :=
  let s := p.1
  let w := s.toMS
  let i0 := s.i₀
  let wCode := octCodeList w
  let act := s.activeParts
  let origFaceCodes := act.map (fun j => (j, wCode - octSlot j))
  let witFaces := witnessedFaceCodes act p.2 w
  Nat.beq witFaces.length act.length &&
  nodupAndLt32 s.allParts &&
  (witFaces.all (fun (j1, _) => isGiraudList (eraseOneNat j1 w))) &&
  all15 (fun k => all16 (fun a =>
    let gwCode := octCodeList (w.map (aglActFast k a))
    let sameW := Nat.beq gwCode wCode
    let fixI0 := Nat.beq (aglActFast k a i0) i0
    Nat.ble wCode gwCode &&
    (!sameW || fixI0) &&
    witFaces.all (fun (j1, fc_min) =>
      let j1_g := aglActFast k a j1
      let f1_code := gwCode - octSlot j1_g
      Nat.ble fc_min f1_code &&
      checkFaceMatch (sameW && fixI0) j1_g f1_code origFaceCodes)))

def giraudCerts0 : List (TemplateShapeNat × List (ℕ × ℕ)) := [
  (.s41 0 16, [(0, 0)]),
  (.s221 1 0 16, [(0, 0), (0, 1)]),
  (.s11111 3 2 1 0 16, [(0, 0), (0, 1), (0, 2), (0, 3)]),
  (.s11111 5 4 1 0 16, [(0, 0), (0, 1), (0, 4), (0, 5)]),
  (.s11111 5 4 3 2 16, [(0, 0), (0, 1), (0, 6), (0, 7)]),
  (.s41 16 0, [(0, 0)]),
  (.s2111 0 2 1 17, [(0, 0), (0, 0), (0, 0)]),
  (.s2111 2 4 1 17, [(0, 0), (0, 3), (0, 0)]),
  (.s311 3 4 17, [(0, 0), (0, 3)]),
  (.s11111 5 4 2 0 17, [(0, 0), (0, 1), (0, 4), (0, 6)]),
  (.s11111 8 5 2 1 17, [(0, 1), (0, 0), (0, 0), (0, 0)]),
  (.s2111 2 8 6 17, [(0, 0), (0, 2), (0, 0)]),
  (.s2111 3 8 6 17, [(0, 0), (0, 2), (0, 0)]),
  (.s2111 8 5 0 17, [(0, 0), (0, 8), (0, 13)]),
  (.s2111 8 6 1 17, [(0, 0), (0, 9), (0, 14)]),
  (.s2111 8 7 4 17, [(0, 0), (0, 12), (0, 15)])
]

def giraudCerts1 : List (TemplateShapeNat × List (ℕ × ℕ)) := [
  (.s11111 9 8 2 0 17, [(0, 0), (0, 1), (0, 8), (0, 10)]),
  (.s11111 9 8 6 4 17, [(0, 0), (0, 1), (0, 12), (0, 14)]),
  (.s11111 10 9 4 2 17, [(0, 1), (0, 2), (0, 10), (0, 12)]),
  (.s11111 12 8 4 3 17, [(0, 0), (0, 4), (0, 11), (0, 12)]),
  (.s11111 12 9 5 3 17, [(0, 1), (0, 4), (0, 11), (0, 13)]),
  (.s2111 16 8 1 17, [(0, 0), (0, 1), (0, 8)]),
  (.s41 17 0, [(0, 0)]),
  (.s11111 17 16 2 0 18, [(3, 1), (0, 0), (0, 0), (0, 2)]),
  (.s2111 17 19 16 0, [(0, 0), (0, 0), (0, 0)]),
  (.s11111 19 16 4 3 18, [(3, 3), (0, 0), (0, 3), (0, 4)]),
  (.s11111 18 17 8 7 19, [(0, 0), (0, 0), (0, 7), (0, 8)]),
  (.s2111 19 8 6 17, [(0, 0), (0, 6), (0, 8)]),
  (.s11111 20 17 4 1 16, [(0, 0), (2, 0), (0, 1), (0, 4)]),
  (.s11111 18 17 8 3 20, [(0, 0), (3, 8), (0, 3), (0, 8)]),
  (.s11111 20 17 8 2 19, [(0, 0), (14, 0), (0, 2), (0, 8)]),
  (.s2111 19 20 18 0, [(0, 0), (0, 0), (14, 0)])
]

def giraudCerts2 : List (TemplateShapeNat × List (ℕ × ℕ)) := [
  (.s11111 21 17 8 3 16, [(0, 0), (8, 14), (0, 3), (0, 8)]),
  (.s11111 21 17 8 2 18, [(0, 0), (0, 0), (0, 2), (0, 8)]),
  (.s11111 19 16 2 1 21, [(8, 2), (0, 0), (0, 1), (0, 2)]),
  (.s11111 21 19 4 2 17, [(0, 0), (0, 0), (0, 2), (0, 4)]),
  (.s11111 21 18 8 5 19, [(0, 0), (0, 0), (0, 5), (0, 8)]),
  (.s2111 19 4 0 21, [(0, 0), (0, 0), (0, 4)]),
  (.s11111 20 18 8 1 21, [(0, 0), (9, 11), (0, 1), (0, 8)]),
  (.s11111 21 20 2 0 19, [(14, 0), (0, 0), (0, 0), (0, 2)]),
  (.s2111 20 21 17 0, [(0, 0), (0, 0), (0, 0)]),
  (.s2111 21 8 4 17, [(0, 0), (0, 4), (0, 8)]),
  (.s11111 22 17 8 6 18, [(0, 0), (3, 4), (0, 6), (0, 8)]),
  (.s11111 22 17 8 3 19, [(0, 0), (6, 2), (0, 3), (0, 8)]),
  (.s11111 22 17 2 1 20, [(0, 0), (3, 0), (0, 1), (0, 2)]),
  (.s11111 22 20 8 4 19, [(14, 0), (6, 2), (0, 4), (0, 8)]),
  (.s11111 22 21 4 0 17, [(0, 0), (7, 2), (0, 0), (0, 4)]),
  (.s11111 22 18 1 0 21, [(0, 0), (6, 4), (0, 0), (0, 1)])
]

def giraudCerts3 : List (TemplateShapeNat × List (ℕ × ℕ)) := [
  (.s11111 21 20 4 2 22, [(3, 2), (6, 3), (0, 2), (0, 4)]),
  (.s2111 22 19 18 0, [(0, 0), (3, 0), (6, 0)]),
  (.s11111 19 17 4 0 23, [(13, 0), (14, 0), (0, 0), (0, 4)]),
  (.s2111 18 23 19 0, [(0, 0), (0, 0), (10, 0)]),
  (.s11111 23 17 4 2 20, [(0, 0), (14, 0), (0, 2), (0, 4)]),
  (.s11111 20 18 1 0 23, [(10, 3), (14, 1), (0, 0), (0, 1)]),
  (.s11111 21 17 2 0 23, [(13, 1), (5, 4), (0, 0), (0, 2)]),
  (.s11111 23 21 18 16 0, [(0, 0), (10, 0), (5, 0), (0, 0)]),
  (.s11111 23 19 8 3 21, [(0, 0), (5, 2), (0, 3), (0, 8)]),
  (.s11111 23 20 8 7 21, [(9, 7), (5, 1), (0, 7), (0, 8)]),
  (.s11111 23 18 4 3 22, [(3, 3), (13, 0), (0, 3), (0, 4)]),
  (.s11111 23 22 4 2 19, [(6, 3), (14, 0), (0, 2), (0, 4)]),
  (.s11111 23 20 8 7 22, [(3, 12), (13, 1), (0, 7), (0, 8)]),
  (.s11111 23 22 8 6 21, [(6, 10), (5, 5), (0, 6), (0, 8)]),
  (.s2111 23 18 17 0, [(0, 0), (13, 0), (10, 0)])
]

/-- The `63` canonical `AGL_1(𝔽_{16})`-orbit generators (`9,732` templates total) paired with
face-minimum witnesses, partitioning Giraud's `32`-part Walsh–Hadamard hypergraph (`t = 4`). -/
def giraud63Certs : List (TemplateShapeNat × List (ℕ × ℕ)) :=
  giraudCerts0 ++ giraudCerts1 ++ giraudCerts2 ++ giraudCerts3

def giraud63OrbitsNat : List TemplateShapeNat := giraud63Certs.map Prod.fst

private theorem validCerts_slice0 : giraudCerts0.all validSingleCert = true := by decide
private theorem validCerts_slice1 : giraudCerts1.all validSingleCert = true := by decide
private theorem validCerts_slice2 : giraudCerts2.all validSingleCert = true := by decide
private theorem validCerts_slice3 : giraudCerts3.all validSingleCert = true := by decide

theorem validCerts_all : giraud63Certs.all validSingleCert = true := by
  simp only [giraud63Certs, List.all_append,
    validCerts_slice0, validCerts_slice1, validCerts_slice2, validCerts_slice3]
  rfl

theorem strictlyInc_wCodes :
    isStrictlyIncNat (giraud63Certs.map (fun p => octCodeList p.1.toMS)) = true := by
  decide

theorem strictlyInc_faceCanons :
    isStrictlyIncNat (mergeSortNat 10 (flatMapList localWitnessFaceCanons giraud63Certs)) = true := by
  decide

theorem sum_orbLen_tag0 :
    sumNatList ((giraud63OrbitsNat.filter (fun s => Nat.beq s.tag 0)).map orbLenOct) = 272 := by
  decide

theorem sum_orbLen_tag1 :
    sumNatList ((giraud63OrbitsNat.filter (fun s => Nat.beq s.tag 1)).map orbLenOct) = 240 := by
  decide

theorem sum_orbLen_tag2 :
    sumNatList ((giraud63OrbitsNat.filter (fun s => Nat.beq s.tag 2)).map orbLenOct) = 120 := by
  decide

theorem sum_orbLen_tag3 :
    sumNatList ((giraud63OrbitsNat.filter (fun s => Nat.beq s.tag 3)).map orbLenOct) = 3600 := by
  decide

theorem sum_orbLen_tag4 :
    sumNatList ((giraud63OrbitsNat.filter (fun s => Nat.beq s.tag 4)).map orbLenOct) = 5500 := by
  decide

end EquivariantAGL16Engine

section OrbitDominationAndAsymptotics

attribute [local irreducible] powL1Tree powR1Tree

private lemma count_mergeNat (x : ℕ) :
    ∀ (fuel : ℕ) (L₁ L₂ : List ℕ), (mergeNat fuel L₁ L₂).count x = L₁.count x + L₂.count x
  | 0, L₁, L₂ => by simp [mergeNat]
  | _ + 1, [], L₂ => by simp [mergeNat]
  | _ + 1, a :: as, [] => by simp [mergeNat]
  | fuel + 1, a :: as, b :: bs => by
    dsimp [mergeNat]
    cases Nat.ble a b <;>
      simp only [Bool.cond_true, Bool.cond_false, List.count_cons, count_mergeNat x fuel] <;>
      omega

private lemma count_splitAlt (x : ℕ) :
    ∀ (L : List ℕ), (splitAlt L).1.count x + (splitAlt L).2.count x = L.count x
  | [] => rfl
  | [_] => by simp [splitAlt]
  | a :: b :: rest => by
    have ih := count_splitAlt x rest
    simp only [splitAlt, List.count_cons]
    omega

private lemma count_mergeSortNat (x : ℕ) :
    ∀ (fuel : ℕ) (L : List ℕ), (mergeSortNat fuel L).count x = L.count x
  | 0, L => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | fuel + 1, a :: b :: rest => by
    dsimp [mergeSortNat]
    rw [count_mergeNat, count_mergeSortNat x fuel, count_mergeSortNat x fuel,
      count_splitAlt x (a :: b :: rest)]

private lemma pairwise_lt_of_isStrictlyIncNat :
    ∀ {L : List ℕ}, isStrictlyIncNat L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
    dsimp [isStrictlyIncNat] at h
    rw [Bool.and_eq_true] at h
    have hxy : x < y := Nat.ble_eq.mp h.1
    have hih := pairwise_lt_of_isStrictlyIncNat h.2
    rcases List.pairwise_cons.mp hih with ⟨hy, _⟩
    refine List.pairwise_cons.mpr ⟨?_, hih⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact hxy
    · exact lt_trans hxy (hy z hzr)

private lemma nodup_of_isStrictlyIncNat {L : List ℕ} (h : isStrictlyIncNat L = true) :
    L.Nodup :=
  (pairwise_lt_of_isStrictlyIncNat h).imp (fun hlt => ne_of_lt hlt)

private lemma nodup_of_mergeSort_strictlyInc {L : List ℕ} {fuel : ℕ}
    (h : isStrictlyIncNat (mergeSortNat fuel L) = true) : L.Nodup := by
  have hpw := nodup_of_isStrictlyIncNat h
  rw [List.nodup_iff_count_le_one] at hpw ⊢
  intro x
  rw [← count_mergeSortNat x fuel L]
  exact hpw x

private lemma memNat_eq_true_iff {x : ℕ} {L : List ℕ} :
    memNat x L = true ↔ x ∈ L := by
  induction L with
  | nil => simp [memNat]
  | cons y ys ih =>
    dsimp [memNat]
    rw [Bool.or_eq_true, Nat.beq_eq, ih, List.mem_cons]

private lemma nodup_and_lt32_of_bool {L : List ℕ} (h : nodupAndLt32 L = true) :
    L.Nodup ∧ ∀ x ∈ L, x < 32 := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | cons x xs ih =>
    dsimp [nodupAndLt32] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hx31, hnot⟩, hxs⟩
    have hxlt : x < 32 := Nat.lt_succ_of_le (Nat.ble_eq.mp hx31)
    have hxnot : x ∉ xs := fun hm => by
      rw [← memNat_eq_true_iff, hnot] at hm; cases hm
    rcases ih hxs with ⟨hnd, hall⟩
    refine ⟨List.nodup_cons.mpr ⟨hxnot, hnd⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hxlt
    · exact hall y hmem

private lemma mem_insDedupNat {x z : ℕ} {L : List ℕ} :
    z ∈ insDedupNat x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insDedupNat]
  | cons y ys ih =>
    dsimp [insDedupNat]
    cases hble : Nat.ble y x
    · simp only [Bool.cond_false]; simp
    · simp only [Bool.cond_true]
      cases hbeq : Nat.beq x y
      · simp only [Bool.cond_false]; simp [ih, or_left_comm]
      · simp only [Bool.cond_true]
        have hxy : x = y := Nat.beq_eq.mp hbeq
        subst hxy; simp

private lemma mem_dedupNatList {c : ℕ} {L : List ℕ} :
    c ∈ dedupNatList L ↔ c ∈ L := by
  induction L with
  | nil => simp [dedupNatList]
  | cons a as ih => dsimp [dedupNatList]; rw [mem_insDedupNat, ih, List.mem_cons]

private lemma mem_mapSndNat {c : ℕ} {L : List (ℕ × ℕ)} :
    c ∈ mapSndNat L ↔ ∃ p ∈ L, p.2 = c := by
  induction L with
  | nil => simp [mapSndNat]
  | cons p ps ih =>
    dsimp [mapSndNat]
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨p, List.mem_cons_self, rfl⟩
      · exact ⟨q, List.mem_cons_of_mem p hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr ⟨q, hmem, rfl⟩

lemma toMS_sub_allParts (s : TemplateShapeNat) :
    ∀ x ∈ s.toMS, x ∈ s.allParts := by
  cases s <;>
    simp [TemplateShapeNat.toMS, TemplateShapeNat.allParts, TemplateShapeNat.activeParts,
      TemplateShapeNat.i₀]

private lemma activeParts_sub_toMS (s : TemplateShapeNat) :
    ∀ j ∈ s.activeParts, j ∈ s.toMS := by
  cases s <;> simp [TemplateShapeNat.activeParts, TemplateShapeNat.toMS]

/-- Convert `s : TemplateShapeNat` (with coordinates `< 32`) to its `List (Fin 32)` multiset. -/
def shapeFinMS (s : TemplateShapeNat) (hlt : ∀ x ∈ s.allParts, x < 32) : List (Fin 32) :=
  s.toMS.attach.map (fun x => ⟨x.1, hlt x.1 (toMS_sub_allParts s x.1 x.2)⟩)

lemma shapeFinMS_map_val (s : TemplateShapeNat) (hlt : ∀ x ∈ s.allParts, x < 32) :
    (shapeFinMS s hlt).map Fin.val = s.toMS := by
  dsimp [shapeFinMS]
  rw [List.map_map]
  change s.toMS.attach.map Subtype.val = s.toMS
  exact List.attach_map_subtype_val s.toMS

lemma shapeFinMS_length (s : TemplateShapeNat) (hlt : ∀ x ∈ s.allParts, x < 32) :
    (shapeFinMS s hlt).length = 5 := by
  have h := congrArg List.length (shapeFinMS_map_val s hlt)
  rw [List.length_map] at h
  rw [h]
  cases s <;> rfl

/-- `Fin 32` singleton index `i₀` of `s : TemplateShapeNat`. -/
def shapeFinI0 (s : TemplateShapeNat) (hlt : ∀ x ∈ s.allParts, x < 32) : Fin 32 :=
  ⟨s.i₀, hlt s.i₀ (by
    dsimp [TemplateShapeNat.allParts]
    exact List.mem_append_right _ (List.mem_singleton_self _))⟩

/-- `Fin 32` active parts of `s : TemplateShapeNat`. -/
def shapeFinActive (s : TemplateShapeNat) (hlt : ∀ x ∈ s.allParts, x < 32) : List (Fin 32) :=
  s.activeParts.attach.map (fun j => ⟨j.1, hlt j.1 (by
    dsimp [TemplateShapeNat.allParts]
    exact List.mem_append_left _ j.2)⟩)

lemma shapeFinActive_map_val (s : TemplateShapeNat) (hlt : ∀ x ∈ s.allParts, x < 32) :
    (shapeFinActive s hlt).map Fin.val = s.activeParts := by
  dsimp [shapeFinActive]
  rw [List.map_map]
  exact List.attach_map_subtype_val s.activeParts

private lemma count_toMS_eq_count_fin (s : TemplateShapeNat)
    (hlt : ∀ x ∈ s.allParts, x < 32) (i : Fin 32) :
    msToVec (shapeFinMS s hlt) i = s.toMS.count i.1 := by
  dsimp [msToVec]
  rw [← List.count_map_of_injective (shapeFinMS s hlt) Fin.val Fin.val_injective i,
    shapeFinMS_map_val]

private lemma count_cons_eq {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    (a :: l).count a = l.count a + 1 := List.count_cons_self

private lemma count_cons_ne {α : Type*} [DecidableEq α] {a b : α} (h : b ≠ a) (l : List α) :
    (b :: l).count a = l.count a := List.count_cons_of_ne h

private lemma msToVec_shapeFinI0 (s : TemplateShapeNat)
    (hnd : s.allParts.Nodup) (hlt : ∀ x ∈ s.allParts, x < 32) :
    msToVec (shapeFinMS s hlt) (shapeFinI0 s hlt) = 1 := by
  rw [count_toMS_eq_count_fin]
  dsimp [shapeFinI0]
  cases s <;>
    simp only [TemplateShapeNat.allParts, TemplateShapeNat.activeParts, TemplateShapeNat.i₀,
      TemplateShapeNat.toMS, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
  · rw [count_cons_ne hnd.1, count_cons_ne hnd.1, count_cons_ne hnd.1,
      count_cons_ne hnd.1, count_cons_eq]; rfl
  · rcases hnd with ⟨⟨_, hai⟩, ⟨hbi, _⟩⟩
    rw [count_cons_ne hai, count_cons_ne hai, count_cons_ne hai, count_cons_ne hbi,
      count_cons_eq]; rfl
  · rcases hnd with ⟨⟨_, hai⟩, ⟨hbi, _⟩⟩
    rw [count_cons_ne hai, count_cons_ne hai, count_cons_ne hbi, count_cons_ne hbi,
      count_cons_eq]; rfl
  · rcases hnd with ⟨⟨_, _, hai⟩, ⟨⟨_, hbi⟩, ⟨hci, _⟩⟩⟩
    rw [count_cons_ne hai, count_cons_ne hai, count_cons_ne hbi, count_cons_ne hci,
      count_cons_eq]; rfl
  · rcases hnd with ⟨⟨_, _, _, hai⟩, ⟨⟨_, _, hbi⟩, ⟨⟨_, hci⟩, ⟨hdi, _⟩⟩⟩⟩
    rw [count_cons_ne hai, count_cons_ne hbi, count_cons_ne hci, count_cons_ne hdi,
      count_cons_eq]; rfl

private lemma pos_msToVec_iff_mem_shapeFinActive (s : TemplateShapeNat)
    (hnd : s.allParts.Nodup) (hlt : ∀ x ∈ s.allParts, x < 32) (j : Fin 32) :
    (j ≠ shapeFinI0 s hlt ∧ 1 ≤ msToVec (shapeFinMS s hlt) j) ↔
      j ∈ shapeFinActive s hlt := by
  rw [count_toMS_eq_count_fin]
  have hmem_act : j ∈ shapeFinActive s hlt ↔ j.1 ∈ s.activeParts := by
    rw [← List.mem_map_of_injective Fin.val_injective, shapeFinActive_map_val]
  have hne_i0 : j ≠ shapeFinI0 s hlt ↔ j.1 ≠ s.i₀ := by
    dsimp [shapeFinI0]; exact ⟨fun h hEq => h (Fin.ext hEq), fun h hEq => h (congrArg Fin.val hEq)⟩
  rw [hmem_act, hne_i0]
  have hpos_iff : 1 ≤ s.toMS.count j.1 ↔ j.1 ∈ s.toMS := List.count_pos_iff
  rw [hpos_iff]
  have htoMS_iff : j.1 ∈ s.toMS ↔ j.1 ∈ s.activeParts ∨ j.1 = s.i₀ := by
    cases s <;>
      simp [TemplateShapeNat.toMS, TemplateShapeNat.activeParts, TemplateShapeNat.i₀] <;> tauto
  rw [htoMS_iff]
  have hi0_not_act : s.i₀ ∉ s.activeParts := by
    dsimp [TemplateShapeNat.allParts] at hnd
    rw [List.nodup_append] at hnd
    intro hm
    exact hnd.2.2 s.i₀ hm s.i₀ (List.mem_singleton_self _) rfl
  constructor
  · rintro ⟨hne, hact | hEq⟩
    · exact hact
    · exact False.elim (hne hEq)
  · intro hact
    exact ⟨fun hEq => hi0_not_act (hEq ▸ hact), Or.inl hact⟩

private lemma prod_erase_eq_one_of_notMem_nat {q : ℕ} {S : Finset (Fin 32)}
    {s : TemplateShapeNat} {hlt : ∀ x ∈ s.allParts, x < 32}
    (hnot : ∀ i ∈ S, i.1 ∉ s.toMS) :
    ∏ i ∈ S, Nat.choose q (msToVec (shapeFinMS s hlt) i) = 1 := by
  refine Finset.prod_eq_one (fun i hi => ?_)
  rw [count_toMS_eq_count_fin, List.count_eq_zero.mpr (hnot i hi), Nat.choose_zero_right]

private lemma prod_choose_shapeFinMS_eq_polyTerm (q : ℕ) (s : TemplateShapeNat)
    (hnd : s.allParts.Nodup) (hlt : ∀ x ∈ s.allParts, x < 32) :
    ∏ i ∈ Finset.univ.erase (shapeFinI0 s hlt),
      Nat.choose q (msToVec (shapeFinMS s hlt) i) = s.polyTerm q := by
  cases s with
  | s41 aN i0N =>
    let a : Fin 32 := ⟨aN, hlt aN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let i₀ : Fin 32 := shapeFinI0 (.s41 aN i0N) hlt
    have hnd' : aN ≠ i0N := by
      simpa [TemplateShapeNat.allParts, TemplateShapeNat.activeParts, TemplateShapeNat.i₀] using hnd
    have hai : a ≠ i₀ := fun h => hnd' (congrArg Fin.val h)
    have ha_mem : a ∈ (Finset.univ : Finset (Fin 32)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩
    rw [← Finset.mul_prod_erase _ _ ha_mem]
    have hca : msToVec (shapeFinMS (.s41 aN i0N) hlt) a = 4 := by
      rw [count_toMS_eq_count_fin]; dsimp [a, TemplateShapeNat.toMS]
      rw [count_cons_eq, count_cons_eq, count_cons_eq, count_cons_eq,
        count_cons_ne (Ne.symm hnd')]; rfl
    have hrest : ∏ i ∈ ((Finset.univ : Finset (Fin 32)).erase i₀).erase a,
        Nat.choose q (msToVec (shapeFinMS (.s41 aN i0N) hlt) i) = 1 := by
      apply prod_erase_eq_one_of_notMem_nat
      intro i hi
      have h1 : i.1 ≠ aN := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have h2 : i.1 ≠ i0N := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      simp [TemplateShapeNat.toMS, h1, h2]
    rw [hca, hrest, mul_one]; rfl
  | s311 aN bN i0N =>
    let a : Fin 32 := ⟨aN, hlt aN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let b : Fin 32 := ⟨bN, hlt bN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let i₀ : Fin 32 := shapeFinI0 (.s311 aN bN i0N) hlt
    have hnd' := hnd
    simp only [TemplateShapeNat.allParts, TemplateShapeNat.activeParts, TemplateShapeNat.i₀,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd'
    rcases hnd' with ⟨⟨habN, haiN⟩, ⟨hbiN, -⟩⟩
    have hab : a ≠ b := fun h => habN (congrArg Fin.val h)
    have hai : a ≠ i₀ := fun h => haiN (congrArg Fin.val h)
    have hbi : b ≠ i₀ := fun h => hbiN (congrArg Fin.val h)
    have ha_mem : a ∈ (Finset.univ : Finset (Fin 32)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩
    rw [← Finset.mul_prod_erase _ _ ha_mem]
    have hb_mem : b ∈ ((Finset.univ : Finset (Fin 32)).erase i₀).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩⟩
    rw [← Finset.mul_prod_erase _ _ hb_mem]
    have hca : msToVec (shapeFinMS (.s311 aN bN i0N) hlt) a = 3 := by
      rw [count_toMS_eq_count_fin]; dsimp [a, TemplateShapeNat.toMS]
      rw [count_cons_eq, count_cons_eq, count_cons_eq, count_cons_ne (Ne.symm habN),
        count_cons_ne (Ne.symm haiN)]; rfl
    have hcb : msToVec (shapeFinMS (.s311 aN bN i0N) hlt) b = 1 := by
      rw [count_toMS_eq_count_fin]; dsimp [b, TemplateShapeNat.toMS]
      rw [count_cons_ne habN, count_cons_ne habN, count_cons_ne habN, count_cons_eq,
        count_cons_ne (Ne.symm hbiN)]; rfl
    have hrest : ∏ i ∈ (((Finset.univ : Finset (Fin 32)).erase i₀).erase a).erase b,
        Nat.choose q (msToVec (shapeFinMS (.s311 aN bN i0N) hlt) i) = 1 := by
      apply prod_erase_eq_one_of_notMem_nat
      intro i hi
      have h1 : i.1 ≠ bN := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have h2 : i.1 ≠ aN := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      have h3 : i.1 ≠ i0N := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
      simp [TemplateShapeNat.toMS, h1, h2, h3]
    rw [hca, hcb, hrest, Nat.choose_one_right]; dsimp [TemplateShapeNat.polyTerm]; ring
  | s221 aN bN i0N =>
    let a : Fin 32 := ⟨aN, hlt aN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let b : Fin 32 := ⟨bN, hlt bN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let i₀ : Fin 32 := shapeFinI0 (.s221 aN bN i0N) hlt
    have hnd' := hnd
    simp only [TemplateShapeNat.allParts, TemplateShapeNat.activeParts, TemplateShapeNat.i₀,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd'
    rcases hnd' with ⟨⟨habN, haiN⟩, ⟨hbiN, -⟩⟩
    have hab : a ≠ b := fun h => habN (congrArg Fin.val h)
    have hai : a ≠ i₀ := fun h => haiN (congrArg Fin.val h)
    have hbi : b ≠ i₀ := fun h => hbiN (congrArg Fin.val h)
    have ha_mem : a ∈ (Finset.univ : Finset (Fin 32)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩
    rw [← Finset.mul_prod_erase _ _ ha_mem]
    have hb_mem : b ∈ ((Finset.univ : Finset (Fin 32)).erase i₀).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩⟩
    rw [← Finset.mul_prod_erase _ _ hb_mem]
    have hca : msToVec (shapeFinMS (.s221 aN bN i0N) hlt) a = 2 := by
      rw [count_toMS_eq_count_fin]; dsimp [a, TemplateShapeNat.toMS]
      rw [count_cons_eq, count_cons_eq, count_cons_ne (Ne.symm habN),
        count_cons_ne (Ne.symm habN), count_cons_ne (Ne.symm haiN)]; rfl
    have hcb : msToVec (shapeFinMS (.s221 aN bN i0N) hlt) b = 2 := by
      rw [count_toMS_eq_count_fin]; dsimp [b, TemplateShapeNat.toMS]
      rw [count_cons_ne habN, count_cons_ne habN, count_cons_eq, count_cons_eq,
        count_cons_ne (Ne.symm hbiN)]; rfl
    have hrest : ∏ i ∈ (((Finset.univ : Finset (Fin 32)).erase i₀).erase a).erase b,
        Nat.choose q (msToVec (shapeFinMS (.s221 aN bN i0N) hlt) i) = 1 := by
      apply prod_erase_eq_one_of_notMem_nat
      intro i hi
      have h1 : i.1 ≠ bN := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have h2 : i.1 ≠ aN := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      have h3 : i.1 ≠ i0N := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
      simp [TemplateShapeNat.toMS, h1, h2, h3]
    rw [hca, hcb, hrest]; dsimp [TemplateShapeNat.polyTerm]; ring
  | s2111 aN bN cN i0N =>
    let a : Fin 32 := ⟨aN, hlt aN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let b : Fin 32 := ⟨bN, hlt bN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let c : Fin 32 := ⟨cN, hlt cN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let i₀ : Fin 32 := shapeFinI0 (.s2111 aN bN cN i0N) hlt
    have hnd' := hnd
    simp only [TemplateShapeNat.allParts, TemplateShapeNat.activeParts, TemplateShapeNat.i₀,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd'
    rcases hnd' with ⟨⟨habN, hacN, haiN⟩, ⟨⟨hbcN, hbiN⟩, ⟨hciN, -⟩⟩⟩
    have hab : a ≠ b := fun h => habN (congrArg Fin.val h)
    have hac : a ≠ c := fun h => hacN (congrArg Fin.val h)
    have hai : a ≠ i₀ := fun h => haiN (congrArg Fin.val h)
    have hbc : b ≠ c := fun h => hbcN (congrArg Fin.val h)
    have hbi : b ≠ i₀ := fun h => hbiN (congrArg Fin.val h)
    have hci : c ≠ i₀ := fun h => hciN (congrArg Fin.val h)
    have ha_mem : a ∈ (Finset.univ : Finset (Fin 32)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩
    rw [← Finset.mul_prod_erase _ _ ha_mem]
    have hb_mem : b ∈ ((Finset.univ : Finset (Fin 32)).erase i₀).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩⟩
    rw [← Finset.mul_prod_erase _ _ hb_mem]
    have hc_mem : c ∈ (((Finset.univ : Finset (Fin 32)).erase i₀).erase a).erase b :=
      Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm,
        Finset.mem_erase.mpr ⟨hci, Finset.mem_univ c⟩⟩⟩
    rw [← Finset.mul_prod_erase _ _ hc_mem]
    have hca : msToVec (shapeFinMS (.s2111 aN bN cN i0N) hlt) a = 2 := by
      rw [count_toMS_eq_count_fin]; dsimp [a, TemplateShapeNat.toMS]
      rw [count_cons_eq, count_cons_eq, count_cons_ne (Ne.symm habN),
        count_cons_ne (Ne.symm hacN), count_cons_ne (Ne.symm haiN)]; rfl
    have hcb : msToVec (shapeFinMS (.s2111 aN bN cN i0N) hlt) b = 1 := by
      rw [count_toMS_eq_count_fin]; dsimp [b, TemplateShapeNat.toMS]
      rw [count_cons_ne habN, count_cons_ne habN, count_cons_eq,
        count_cons_ne (Ne.symm hbcN), count_cons_ne (Ne.symm hbiN)]; rfl
    have hcc : msToVec (shapeFinMS (.s2111 aN bN cN i0N) hlt) c = 1 := by
      rw [count_toMS_eq_count_fin]; dsimp [c, TemplateShapeNat.toMS]
      rw [count_cons_ne hacN, count_cons_ne hacN, count_cons_ne hbcN, count_cons_eq,
        count_cons_ne (Ne.symm hciN)]; rfl
    have hrest : ∏ i ∈ ((((Finset.univ : Finset (Fin 32)).erase i₀).erase a).erase b).erase c,
        Nat.choose q (msToVec (shapeFinMS (.s2111 aN bN cN i0N) hlt) i) = 1 := by
      apply prod_erase_eq_one_of_notMem_nat
      intro i hi
      have h1 : i.1 ≠ cN := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have h2 : i.1 ≠ bN := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      have h3 : i.1 ≠ aN := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
      have h4 : i.1 ≠ i0N := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).2).1 (Fin.ext h)
      simp [TemplateShapeNat.toMS, h1, h2, h3, h4]
    rw [hca, hcb, hcc, hrest, Nat.choose_one_right]; dsimp [TemplateShapeNat.polyTerm]; ring
  | s11111 aN bN cN dN i0N =>
    let a : Fin 32 := ⟨aN, hlt aN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let b : Fin 32 := ⟨bN, hlt bN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let c : Fin 32 := ⟨cN, hlt cN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let d : Fin 32 := ⟨dN, hlt dN (by simp [TemplateShapeNat.allParts, TemplateShapeNat.activeParts])⟩
    let i₀ : Fin 32 := shapeFinI0 (.s11111 aN bN cN dN i0N) hlt
    have hnd' := hnd
    simp only [TemplateShapeNat.allParts, TemplateShapeNat.activeParts, TemplateShapeNat.i₀,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd'
    rcases hnd' with ⟨⟨habN, hacN, hadN, haiN⟩, ⟨⟨hbcN, hbdN, hbiN⟩, ⟨⟨hcdN, hciN⟩, ⟨hdiN, -⟩⟩⟩⟩
    have hab : a ≠ b := fun h => habN (congrArg Fin.val h)
    have hac : a ≠ c := fun h => hacN (congrArg Fin.val h)
    have had : a ≠ d := fun h => hadN (congrArg Fin.val h)
    have hai : a ≠ i₀ := fun h => haiN (congrArg Fin.val h)
    have hbc : b ≠ c := fun h => hbcN (congrArg Fin.val h)
    have hbd : b ≠ d := fun h => hbdN (congrArg Fin.val h)
    have hbi : b ≠ i₀ := fun h => hbiN (congrArg Fin.val h)
    have hcd : c ≠ d := fun h => hcdN (congrArg Fin.val h)
    have hci : c ≠ i₀ := fun h => hciN (congrArg Fin.val h)
    have hdi : d ≠ i₀ := fun h => hdiN (congrArg Fin.val h)
    have ha_mem : a ∈ (Finset.univ : Finset (Fin 32)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩
    rw [← Finset.mul_prod_erase _ _ ha_mem]
    have hb_mem : b ∈ ((Finset.univ : Finset (Fin 32)).erase i₀).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩⟩
    rw [← Finset.mul_prod_erase _ _ hb_mem]
    have hc_mem : c ∈ (((Finset.univ : Finset (Fin 32)).erase i₀).erase a).erase b :=
      Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm,
        Finset.mem_erase.mpr ⟨hci, Finset.mem_univ c⟩⟩⟩
    rw [← Finset.mul_prod_erase _ _ hc_mem]
    have hd_mem : d ∈ ((((Finset.univ : Finset (Fin 32)).erase i₀).erase a).erase b).erase c :=
      Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨hbd.symm,
        Finset.mem_erase.mpr ⟨had.symm, Finset.mem_erase.mpr ⟨hdi, Finset.mem_univ d⟩⟩⟩⟩
    rw [← Finset.mul_prod_erase _ _ hd_mem]
    have hca : msToVec (shapeFinMS (.s11111 aN bN cN dN i0N) hlt) a = 1 := by
      rw [count_toMS_eq_count_fin]; dsimp [a, TemplateShapeNat.toMS]
      rw [count_cons_eq, count_cons_ne (Ne.symm habN), count_cons_ne (Ne.symm hacN),
        count_cons_ne (Ne.symm hadN), count_cons_ne (Ne.symm haiN)]; rfl
    have hcb : msToVec (shapeFinMS (.s11111 aN bN cN dN i0N) hlt) b = 1 := by
      rw [count_toMS_eq_count_fin]; dsimp [b, TemplateShapeNat.toMS]
      rw [count_cons_ne habN, count_cons_eq, count_cons_ne (Ne.symm hbcN),
        count_cons_ne (Ne.symm hbdN), count_cons_ne (Ne.symm hbiN)]; rfl
    have hcc : msToVec (shapeFinMS (.s11111 aN bN cN dN i0N) hlt) c = 1 := by
      rw [count_toMS_eq_count_fin]; dsimp [c, TemplateShapeNat.toMS]
      rw [count_cons_ne hacN, count_cons_ne hbcN, count_cons_eq,
        count_cons_ne (Ne.symm hcdN), count_cons_ne (Ne.symm hciN)]; rfl
    have hcd' : msToVec (shapeFinMS (.s11111 aN bN cN dN i0N) hlt) d = 1 := by
      rw [count_toMS_eq_count_fin]; dsimp [d, TemplateShapeNat.toMS]
      rw [count_cons_ne hadN, count_cons_ne hbdN, count_cons_ne hcdN, count_cons_eq,
        count_cons_ne (Ne.symm hdiN)]; rfl
    have hrest : ∏ i ∈
        (((((Finset.univ : Finset (Fin 32)).erase i₀).erase a).erase b).erase c).erase d,
        Nat.choose q (msToVec (shapeFinMS (.s11111 aN bN cN dN i0N) hlt) i) = 1 := by
      apply prod_erase_eq_one_of_notMem_nat
      intro i hi
      have h1 : i.1 ≠ dN := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have h2 : i.1 ≠ cN := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      have h3 : i.1 ≠ bN := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
      have h4 : i.1 ≠ aN := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).2).1 (Fin.ext h)
      have h5 : i.1 ≠ i0N := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).2).2).1 (Fin.ext h)
      simp [TemplateShapeNat.toMS, h1, h2, h3, h4, h5]
    rw [hca, hcb, hcc, hcd', hrest, Nat.choose_one_right]; dsimp [TemplateShapeNat.polyTerm]; ring

private lemma witnessedFaceCodes_spec :
    ∀ (act : List ℕ) (ws : List (ℕ × ℕ)) (w : List ℕ),
      (witnessedFaceCodes act ws w).length = act.length →
      ∀ j ∈ act, ∃ g : Fin 15 × Fin 16,
        (j, octCodeList ((eraseOneNat j w).map (aglActFast g.1.1 g.2.1))) ∈
          witnessedFaceCodes act ws w
  | [], _, _, _, j, hj => False.elim (List.not_mem_nil hj)
  | j₀ :: js, [], _, hlen, _, _ => by
    dsimp [witnessedFaceCodes] at hlen; omega
  | j₀ :: js, (kf, af) :: ws, w, hlen, j, hj => by
    dsimp [witnessedFaceCodes] at hlen ⊢
    cases hcond : (Nat.ble kf 14 && Nat.ble af 15)
    · simp only [hcond, Bool.cond_false, List.length_nil] at hlen
      omega
    · simp only [hcond, Bool.cond_true, List.length_cons] at hlen ⊢
      rw [Bool.and_eq_true] at hcond
      have hkf : kf < 15 := Nat.lt_succ_of_le (Nat.ble_eq.mp hcond.1)
      have haf : af < 16 := Nat.lt_succ_of_le (Nat.ble_eq.mp hcond.2)
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact ⟨(⟨kf, hkf⟩, ⟨af, haf⟩), List.mem_cons_self⟩
      · rcases witnessedFaceCodes_spec js ws w (by omega) j hmem with ⟨g, hg⟩
        exact ⟨g, List.mem_cons_of_mem _ hg⟩

private lemma checkFaceMatch_spec (sameWAndI0 : Bool) (j1_g f1_code : ℕ) :
    ∀ (L : List (ℕ × ℕ)),
      checkFaceMatch sameWAndI0 j1_g f1_code L = true →
      ∀ p2 ∈ L, f1_code = p2.2 → sameWAndI0 = true ∧ j1_g = p2.1
  | [], _, p2, hp2, _ => False.elim (List.not_mem_nil hp2)
  | (j2, f2_code) :: rest, h, p2, hp2, hEq => by
    dsimp [checkFaceMatch] at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp2 with rfl | hmem
    · dsimp at hEq
      subst hEq
      have htrue : Nat.beq f1_code f1_code = true := Nat.beq_eq.mpr rfl
      rw [htrue] at h
      simp [Bool.and_eq_true, Nat.beq_eq] at h
      exact h.1
    · exact checkFaceMatch_spec sameWAndI0 j1_g f1_code rest h.2 p2 hmem hEq

private lemma actVec_lt8_of_shape (s : TemplateShapeNat)
    (hlt : ∀ x ∈ s.allParts, x < 32) (g : Fin 15 × Fin 16) (i : Fin 32) :
    actVec g (msToVec (shapeFinMS s hlt)) i < 8 := by
  rw [← msToVec_map_aglActIdx]
  dsimp [msToVec]
  have hle : ((shapeFinMS s hlt).map (aglActIdx g)).count i ≤
      ((shapeFinMS s hlt).map (aglActIdx g)).length := List.count_le_length
  rw [List.length_map, shapeFinMS_length] at hle
  omega

private lemma octCode_map_aglActFast (ms : List (Fin 32)) (g : Fin 15 × Fin 16) :
    octCodeList ((ms.map Fin.val).map (aglActFast g.1.1 g.2.1)) =
      octCodeVec (actVec g (msToVec ms)) := by
  have hmap : (ms.map Fin.val).map (aglActFast g.1.1 g.2.1) =
      (ms.map (aglActIdx g)).map Fin.val := by
    rw [List.map_map, List.map_map]; rfl
  rw [hmap, octCodeList_map_val, msToVec_map_aglActIdx]

/-- Orbit of `s` represented by `(octCodeVec (g · w₀), g · i₀)` pairs in `ℕ × Fin 32`. -/
def orbCodePairs (s : TemplateShapeNat) (hlt : ∀ x ∈ s.allParts, x < 32) :
    Finset (ℕ × Fin 32) :=
  (Finset.univ : Finset (Fin 15 × Fin 16)).image (fun g =>
    (octCodeVec (actVec g (msToVec (shapeFinMS s hlt))), aglActIdx g (shapeFinI0 s hlt)))

private lemma card_orbCodePairs (p : TemplateShapeNat × List (ℕ × ℕ))
    (hvalid : validSingleCert p = true) :
    let s := p.1
    have hlt : ∀ x ∈ s.allParts, x < 32 := by
      dsimp [validSingleCert] at hvalid
      simp only [Bool.and_eq_true] at hvalid
      exact (nodup_and_lt32_of_bool hvalid.1.1.2).2
    (orbCodePairs s hlt).card = orbLenOct s := by
  intro s hlt
  dsimp [validSingleCert] at hvalid
  simp only [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨_, hloop⟩
  rw [all15_eq_true_iff] at hloop
  have hstab_fix : ∀ h : Fin 15 × Fin 16,
      actVec h (msToVec (shapeFinMS s hlt)) = msToVec (shapeFinMS s hlt) →
      aglActIdx h (shapeFinI0 s hlt) = shapeFinI0 s hlt := by
    intro h hEq
    have hh := (all16_eq_true_iff _).mp (hloop h.1) h.2
    simp only [Bool.and_eq_true] at hh
    have himp := hh.1.2
    have hcode : Nat.beq (octCodeList (s.toMS.map (aglActFast h.1.1 h.2.1)))
        (octCodeList s.toMS) = true := by
      rw [Nat.beq_eq, ← shapeFinMS_map_val s hlt, octCode_map_aglActFast,
        octCodeList_map_val, hEq]
    rw [hcode] at himp
    apply Fin.ext
    dsimp [aglActIdx, shapeFinI0, s]
    exact Nat.beq_eq.mp (by simpa using himp)
  let w₀ := msToVec (shapeFinMS s hlt)
  let i₀ := shapeFinI0 s hlt
  let φ : Fin 15 × Fin 16 → ℕ × Fin 32 :=
    fun g => (octCodeVec (actVec g w₀), aglActIdx g i₀)
  let Stab : Finset (Fin 15 × Fin 16) :=
    Finset.univ.filter (fun h => actVec h w₀ = w₀)
  have hStab_card : Stab.card = stabCountOct s := by
    dsimp [stabCountOct]
    rw [sum15_eq_finset_sum]
    have hsum2 : (∑ k : Fin 15, sum16 (fun a =>
        cond (Nat.beq (octCodeList (s.toMS.map (aglActFast k.1 a))) (octCodeList s.toMS)) 1 0)) =
        ∑ g : Fin 15 × Fin 16,
          cond (Nat.beq (octCodeList (s.toMS.map (aglActFast g.1.1 g.2.1)))
            (octCodeList s.toMS)) 1 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun k _ => sum16_eq_finset_sum _)
    rw [hsum2]
    dsimp [Stab]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    have hiff : Nat.beq (octCodeList (s.toMS.map (aglActFast h.1.1 h.2.1)))
        (octCodeList s.toMS) = true ↔ actVec h w₀ = w₀ := by
      rw [Nat.beq_eq, ← shapeFinMS_map_val s hlt, octCode_map_aglActFast,
        octCodeList_map_val,
        octCodeVec_eq_iff (actVec_lt8_of_shape s hlt h)
          (by simpa [actVec_idG] using actVec_lt8_of_shape s hlt idG)]
    by_cases heq : actVec h w₀ = w₀
    · simp only [heq, ↓reduceIte, hiff.mpr heq, Bool.cond_true]
    · simp only [heq, ↓reduceIte]
      cases hb : Nat.beq (octCodeList (s.toMS.map (aglActFast h.1.1 h.2.1))) (octCodeList s.toMS)
      · rfl
      · exact False.elim (heq (hiff.mp hb))
  have hStab_pos : 0 < stabCountOct s := by
    rw [← hStab_card]
    refine Finset.card_pos.mpr ⟨idG, ?_⟩
    simp [Stab, actVec_idG]
  have hfiber_card : ∀ x ∈ orbCodePairs s hlt,
      (Finset.univ.filter (fun g => φ g = x)).card = Stab.card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨g₀, -, rfl⟩
    refine Finset.card_bij (fun g _ => mulG (invG g₀) g) ?_ ?_ ?_
    · intro g hg
      have hφ := (Finset.mem_filter.mp hg).2
      have hcode := (Prod.mk.inj hφ).1
      have hvec : actVec g w₀ = actVec g₀ w₀ :=
        (octCodeVec_eq_iff (actVec_lt8_of_shape s hlt g) (actVec_lt8_of_shape s hlt g₀)).mp hcode
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [actVec_mulG, hvec, actVec_invG_left]
    · intro g₁ _ g₂ _ hEq
      have := congrArg (mulG g₀) hEq
      rwa [← mulG_assoc, ← mulG_assoc, mulG_invG_right, mulG_idG_left, mulG_idG_left] at this
    · intro h hh
      have hhEq : actVec h w₀ = w₀ := (Finset.mem_filter.mp hh).2
      refine ⟨mulG g₀ h, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · dsimp [φ]; rw [actVec_mulG, hhEq]
        · dsimp [φ]; rw [aglActIdx_mulG, hstab_fix h hhEq]
      · rw [← mulG_assoc, mulG_invG_left, mulG_idG_left]
  have htot : (orbCodePairs s hlt).card * stabCountOct s = 240 := by
    have huniv : (Finset.univ : Finset (Fin 15 × Fin 16)).card = 240 := by simp
    rw [← huniv, ← hStab_card, Finset.card_eq_sum_card_image φ Finset.univ]
    change (orbCodePairs s hlt).card * Stab.card =
      ∑ x ∈ orbCodePairs s hlt, (Finset.univ.filter (fun g => φ g = x)).card
    rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
  dsimp [orbLenOct]
  rw [← htot, Nat.mul_div_cancel _ hStab_pos]

private lemma sumNatList_eq_list_sum (L : List ℕ) : sumNatList L = L.sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [List.sum_cons]; exact congrArg (x + ·) ih

private lemma sum_orbLen_polyTerm (q : ℕ) :
    (giraud63OrbitsNat.map (fun s => orbLenOct s * s.polyTerm q)).sum =
      272 * Nat.choose q 4 +
      240 * (q * Nat.choose q 3) +
      120 * (Nat.choose q 2) ^ 2 +
      3600 * (q ^ 2 * Nat.choose q 2) +
      5500 * q ^ 4 := by
  have hpoint : ∀ L : List TemplateShapeNat,
      (L.map (fun s => orbLenOct s * s.polyTerm q)).sum =
        ((L.filter (fun s => Nat.beq s.tag 0)).map orbLenOct).sum * Nat.choose q 4 +
        ((L.filter (fun s => Nat.beq s.tag 1)).map orbLenOct).sum * (q * Nat.choose q 3) +
        ((L.filter (fun s => Nat.beq s.tag 2)).map orbLenOct).sum * (Nat.choose q 2) ^ 2 +
        ((L.filter (fun s => Nat.beq s.tag 3)).map orbLenOct).sum * (q ^ 2 * Nat.choose q 2) +
        ((L.filter (fun s => Nat.beq s.tag 4)).map orbLenOct).sum * q ^ 4 := by
    intro L
    induction L with
    | nil => simp
    | cons s ss ih =>
      rw [List.map_cons, List.sum_cons, ih]
      cases s <;>
        simp [TemplateShapeNat.tag, TemplateShapeNat.polyTerm] <;> ring
  rw [hpoint giraud63OrbitsNat,
    ← sumNatList_eq_list_sum, sum_orbLen_tag0,
    ← sumNatList_eq_list_sum, sum_orbLen_tag1,
    ← sumNatList_eq_list_sum, sum_orbLen_tag2,
    ← sumNatList_eq_list_sum, sum_orbLen_tag3,
    ← sumNatList_eq_list_sum, sum_orbLen_tag4]

private def decodeOct (c : ℕ) : Fin 32 → ℕ := fun i => (c / 8 ^ i.1) % 8

private lemma decodeOct_octCodeVec {f : Fin 32 → ℕ} (hf : ∀ i : Fin 32, f i < 8) :
    decodeOct (octCodeVec f) = f := by
  ext i
  let S_lo : ℕ := ∑ u ∈ Finset.univ.filter (fun u : Fin 32 => u.1 < i.1), f u * 8 ^ u.1
  let S_hi : ℕ := ∑ u ∈ Finset.univ.filter (fun u : Fin 32 => i.1 < u.1), f u * 8 ^ (u.1 - (i.1 + 1))
  have hlo_lt : S_lo < 8 ^ i.1 := by
    have hEq : S_lo = prefixOct i.1 (by omega) f := by
      rw [prefixOct_eq_sum]
      refine Finset.sum_bij (fun u hu => ⟨u.1, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ _ u₂ _ h => Fin.ext (Fin.mk.inj h))
        (fun v _ => ⟨⟨v.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hEq]
    exact prefixOct_lt i.1 (by omega) hf
  have hsplit : octCodeVec f = S_lo + 8 ^ i.1 * (f i + 8 * S_hi) := by
    dsimp [octCodeVec]
    have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 32))
      (fun u => f u * 8 ^ u.1) (Finset.mem_univ i)
    rw [← htot]
    have hpart : Finset.univ.erase i =
        Finset.univ.filter (fun u : Fin 32 => u.1 < i.1) ∪
        Finset.univ.filter (fun u : Fin 32 => i.1 < u.1) := by
      ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ⟨fun hne => lt_or_gt_of_ne (fun h => hne (Fin.ext h)),
        fun h => by rcases h with h | h <;> exact fun hEq => by subst hEq; omega⟩
    have hdisj : Disjoint
        (Finset.univ.filter (fun u : Fin 32 => u.1 < i.1))
        (Finset.univ.filter (fun u : Fin 32 => i.1 < u.1)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      omega
    rw [hpart, Finset.sum_union hdisj]
    have hhi : (∑ u ∈ Finset.univ.filter (fun u : Fin 32 => i.1 < u.1), f u * 8 ^ u.1) =
        8 ^ (i.1 + 1) * S_hi := by
      dsimp [S_hi]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hgt : i.1 + 1 ≤ u.1 := (Finset.mem_filter.mp hu).2
      have hpow : 8 ^ (i.1 + 1) * 8 ^ (u.1 - (i.1 + 1)) = 8 ^ u.1 := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hgt]
      calc f u * 8 ^ u.1 = f u * (8 ^ (i.1 + 1) * 8 ^ (u.1 - (i.1 + 1))) := by rw [hpow]
        _ = 8 ^ (i.1 + 1) * (f u * 8 ^ (u.1 - (i.1 + 1))) := by ring
    change f i * 8 ^ i.1 + (S_lo + _) = _
    rw [hhi, Nat.pow_succ]
    ring
  dsimp [decodeOct]
  have hpos : 0 < 8 ^ i.1 := Nat.pow_pos (by norm_num)
  rw [hsplit, Nat.add_comm S_lo, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlo_lt, add_zero,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf i)]

private lemma cert_allParts_lt32 {c : TemplateShapeNat × List (ℕ × ℕ)}
    (hv : validSingleCert c = true) : ∀ x ∈ c.1.allParts, x < 32 := by
  dsimp [validSingleCert] at hv
  simp only [Bool.and_eq_true] at hv
  exact (nodup_and_lt32_of_bool hv.1.1.2).2

private lemma cert_allParts_nodup {c : TemplateShapeNat × List (ℕ × ℕ)}
    (hv : validSingleCert c = true) : c.1.allParts.Nodup := by
  dsimp [validSingleCert] at hv
  simp only [Bool.and_eq_true] at hv
  exact (nodup_and_lt32_of_bool hv.1.1.2).1

private lemma cert_wCode_min {c : TemplateShapeNat × List (ℕ × ℕ)}
    (hv : validSingleCert c = true) (g : Fin 15 × Fin 16) :
    octCodeList c.1.toMS ≤
      octCodeVec (actVec g (msToVec (shapeFinMS c.1 (cert_allParts_lt32 hv)))) := by
  have hv' := hv
  dsimp [validSingleCert] at hv'
  simp only [Bool.and_eq_true] at hv'
  have hg := (all16_eq_true_iff _).mp ((all15_eq_true_iff _).mp hv'.2 g.1) g.2
  simp only [Bool.and_eq_true] at hg
  have hle := Nat.ble_eq.mp hg.1.1
  rw [← octCode_map_aglActFast, shapeFinMS_map_val]
  exact hle

private lemma cert_vec_ne_of_ne {K : ℕ} {cert : Fin K → TemplateShapeNat × List (ℕ × ℕ)}
    (hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true)
    (hw_inj : Function.Injective (fun idx : Fin K => octCodeList (cert idx).1.toMS))
    {idx₁ idx₂ : Fin K} (g₁ g₂ : Fin 15 × Fin 16) (hne : idx₁ ≠ idx₂) :
    actVec g₁ (msToVec (shapeFinMS (cert idx₁).1 (cert_allParts_lt32 (hall_valid idx₁)))) ≠
      actVec g₂ (msToVec (shapeFinMS (cert idx₂).1 (cert_allParts_lt32 (hall_valid idx₂)))) := by
  intro hEq
  have h1 : octCodeList (cert idx₁).1.toMS ≤ octCodeList (cert idx₂).1.toMS := by
    have hEq1 : actVec (mulG (invG g₂) g₁)
        (msToVec (shapeFinMS (cert idx₁).1 (cert_allParts_lt32 (hall_valid idx₁)))) =
        msToVec (shapeFinMS (cert idx₂).1 (cert_allParts_lt32 (hall_valid idx₂))) := by
      rw [actVec_mulG, hEq, actVec_invG_left]
    have hle := cert_wCode_min (hall_valid idx₁) (mulG (invG g₂) g₁)
    rwa [hEq1, ← octCodeList_map_val, shapeFinMS_map_val] at hle
  have h2 : octCodeList (cert idx₂).1.toMS ≤ octCodeList (cert idx₁).1.toMS := by
    have hEq2 : actVec (mulG (invG g₁) g₂)
        (msToVec (shapeFinMS (cert idx₂).1 (cert_allParts_lt32 (hall_valid idx₂)))) =
        msToVec (shapeFinMS (cert idx₁).1 (cert_allParts_lt32 (hall_valid idx₁))) := by
      rw [actVec_mulG, ← hEq, actVec_invG_left]
    have hle := cert_wCode_min (hall_valid idx₂) (mulG (invG g₁) g₂)
    rwa [hEq2, ← octCodeList_map_val, shapeFinMS_map_val] at hle
  exact hne (hw_inj (le_antisymm h1 h2))

private lemma cert_face_rigidity {K : ℕ} {cert : Fin K → TemplateShapeNat × List (ℕ × ℕ)}
    (hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true)
    (hface_disj : ∀ idx₁ idx₂ : Fin K, idx₁ ≠ idx₂ →
      ∀ x, x ∈ localWitnessFaceCanons (cert idx₁) → x ∉ localWitnessFaceCanons (cert idx₂))
    (idx₁ idx₂ : Fin K) (g₁ g₂ : Fin 15 × Fin 16) (j₁ j₂ : Fin 32)
    (hj₁ : j₁ ∈ shapeFinActive (cert idx₁).1 (cert_allParts_lt32 (hall_valid idx₁)))
    (hj₂ : j₂ ∈ shapeFinActive (cert idx₂).1 (cert_allParts_lt32 (hall_valid idx₂)))
    (hFaceEq :
      actVec g₁ (faceVec (msToVec (shapeFinMS (cert idx₁).1
        (cert_allParts_lt32 (hall_valid idx₁)))) j₁) =
      actVec g₂ (faceVec (msToVec (shapeFinMS (cert idx₂).1
        (cert_allParts_lt32 (hall_valid idx₂)))) j₂)) :
    idx₁ = idx₂ ∧
    octCodeVec (actVec g₁ (msToVec (shapeFinMS (cert idx₁).1
      (cert_allParts_lt32 (hall_valid idx₁))))) =
      octCodeVec (actVec g₂ (msToVec (shapeFinMS (cert idx₂).1
        (cert_allParts_lt32 (hall_valid idx₂))))) ∧
    aglActIdx g₁ (shapeFinI0 (cert idx₁).1 (cert_allParts_lt32 (hall_valid idx₁))) =
      aglActIdx g₂ (shapeFinI0 (cert idx₂).1 (cert_allParts_lt32 (hall_valid idx₂))) ∧
    aglActIdx g₁ j₁ = aglActIdx g₂ j₂ := by
  have hidx_eq : idx₁ = idx₂ := by
    have hv₁ := hall_valid idx₁
    have hv₂ := hall_valid idx₂
    dsimp [validSingleCert] at hv₁ hv₂
    simp only [Bool.and_eq_true, Nat.beq_eq] at hv₁ hv₂
    have hj₁N : j₁.1 ∈ (cert idx₁).1.activeParts := by
      rw [← shapeFinActive_map_val _ (cert_allParts_lt32 (hall_valid idx₁))]
      exact List.mem_map_of_mem hj₁
    have hj₂N : j₂.1 ∈ (cert idx₂).1.activeParts := by
      rw [← shapeFinActive_map_val _ (cert_allParts_lt32 (hall_valid idx₂))]
      exact List.mem_map_of_mem hj₂
    rcases witnessedFaceCodes_spec _ _ _ hv₁.1.1.1 j₁.1 hj₁N with ⟨hw₁, hmem_w₁⟩
    rcases witnessedFaceCodes_spec _ _ _ hv₂.1.1.1 j₂.1 hj₂N with ⟨hw₂, hmem_w₂⟩
    let fc₁ := octCodeList
      ((eraseOneNat j₁.1 (cert idx₁).1.toMS).map (aglActFast hw₁.1.1 hw₁.2.1))
    let fc₂ := octCodeList
      ((eraseOneNat j₂.1 (cert idx₂).1.toMS).map (aglActFast hw₂.1.1 hw₂.2.1))
    have hj₁_in_ms : j₁ ∈ shapeFinMS (cert idx₁).1 (cert_allParts_lt32 (hall_valid idx₁)) := by
      rw [← List.mem_map_of_injective Fin.val_injective, shapeFinMS_map_val]
      exact activeParts_sub_toMS _ j₁.1 hj₁N
    have hj₂_in_ms : j₂ ∈ shapeFinMS (cert idx₂).1 (cert_allParts_lt32 (hall_valid idx₂)) := by
      rw [← List.mem_map_of_injective Fin.val_injective, shapeFinMS_map_val]
      exact activeParts_sub_toMS _ j₂.1 hj₂N
    have hfc₁_vec : fc₁ = octCodeVec (actVec hw₁ (faceVec
        (msToVec (shapeFinMS (cert idx₁).1 (cert_allParts_lt32 (hall_valid idx₁)))) j₁)) := by
      dsimp [fc₁]
      rw [← shapeFinMS_map_val _ (cert_allParts_lt32 (hall_valid idx₁)), ← map_val_eraseOne,
        octCode_map_aglActFast, msToVec_eraseOne hj₁_in_ms]
    have hfc₂_vec : fc₂ = octCodeVec (actVec hw₂ (faceVec
        (msToVec (shapeFinMS (cert idx₂).1 (cert_allParts_lt32 (hall_valid idx₂)))) j₂)) := by
      dsimp [fc₂]
      rw [← shapeFinMS_map_val _ (cert_allParts_lt32 (hall_valid idx₂)), ← map_val_eraseOne,
        octCode_map_aglActFast, msToVec_eraseOne hj₂_in_ms]
    have hle12 : fc₁ ≤ fc₂ := by
      let g := mulG hw₂ (mulG (invG g₂) g₁)
      have hloop₁ := (all16_eq_true_iff _).mp ((all15_eq_true_iff _).mp hv₁.2 g.1) g.2
      simp only [Bool.and_eq_true] at hloop₁
      have hall_wit := List.all_eq_true.mp hloop₁.2 _ hmem_w₁
      simp only [Bool.and_eq_true] at hall_wit
      have hble := Nat.ble_eq.mp hall_wit.1
      have hsub_eq : octCodeList ((cert idx₁).1.toMS.map (aglActFast g.1.1 g.2.1)) -
          octSlot (aglActFast g.1.1 g.2.1 j₁.1) = fc₂ := by
        rw [← shapeFinMS_map_val _ (cert_allParts_lt32 (hall_valid idx₁)), octCode_map_aglActFast]
        change octCodeVec (actVec g (msToVec _)) - octSlot (aglActIdx g j₁).1 = fc₂
        have hpos : 1 ≤ actVec g
            (msToVec (shapeFinMS (cert idx₁).1 (cert_allParts_lt32 (hall_valid idx₁))))
            (aglActIdx g j₁) := by
          rw [actVec_apply_actIdx]
          exact ((pos_msToVec_iff_mem_shapeFinActive _
            (cert_allParts_nodup (hall_valid idx₁))
            (cert_allParts_lt32 (hall_valid idx₁)) j₁).mpr hj₁).2
        rw [← octCodeVec_faceVec hpos, faceVec_actVec, hfc₂_vec]
        congr 1
        dsimp [g]
        rw [actVec_mulG, actVec_mulG, hFaceEq, actVec_invG_left]
      rwa [hsub_eq] at hble
    have hle21 : fc₂ ≤ fc₁ := by
      let g := mulG hw₁ (mulG (invG g₁) g₂)
      have hloop₂ := (all16_eq_true_iff _).mp ((all15_eq_true_iff _).mp hv₂.2 g.1) g.2
      simp only [Bool.and_eq_true] at hloop₂
      have hall_wit := List.all_eq_true.mp hloop₂.2 _ hmem_w₂
      simp only [Bool.and_eq_true] at hall_wit
      have hble := Nat.ble_eq.mp hall_wit.1
      have hsub_eq : octCodeList ((cert idx₂).1.toMS.map (aglActFast g.1.1 g.2.1)) -
          octSlot (aglActFast g.1.1 g.2.1 j₂.1) = fc₁ := by
        rw [← shapeFinMS_map_val _ (cert_allParts_lt32 (hall_valid idx₂)), octCode_map_aglActFast]
        change octCodeVec (actVec g (msToVec _)) - octSlot (aglActIdx g j₂).1 = fc₁
        have hpos : 1 ≤ actVec g
            (msToVec (shapeFinMS (cert idx₂).1 (cert_allParts_lt32 (hall_valid idx₂))))
            (aglActIdx g j₂) := by
          rw [actVec_apply_actIdx]
          exact ((pos_msToVec_iff_mem_shapeFinActive _
            (cert_allParts_nodup (hall_valid idx₂))
            (cert_allParts_lt32 (hall_valid idx₂)) j₂).mpr hj₂).2
        rw [← octCodeVec_faceVec hpos, faceVec_actVec, hfc₁_vec]
        congr 1
        dsimp [g]
        rw [actVec_mulG, actVec_mulG, ← hFaceEq, actVec_invG_left]
      rwa [hsub_eq] at hble
    have hfc_eq : fc₁ = fc₂ := le_antisymm hle12 hle21
    have hmem_loc₁ : fc₁ ∈ localWitnessFaceCanons (cert idx₁) := by
      dsimp [localWitnessFaceCanons]
      rw [mem_dedupNatList, mem_mapSndNat]
      exact ⟨(j₁.1, fc₁), hmem_w₁, rfl⟩
    have hmem_loc₂ : fc₁ ∈ localWitnessFaceCanons (cert idx₂) := by
      rw [hfc_eq]
      dsimp [localWitnessFaceCanons]
      rw [mem_dedupNatList, mem_mapSndNat]
      exact ⟨(j₂.1, fc₂), hmem_w₂, rfl⟩
    by_contra hne
    exact hface_disj idx₁ idx₂ hne fc₁ hmem_loc₁ hmem_loc₂
  subst hidx_eq
  have hv := hall_valid idx₁
  have hlt₁ := cert_allParts_lt32 hv
  have hnd₁ := cert_allParts_nodup hv
  dsimp [validSingleCert] at hv
  simp only [Bool.and_eq_true, Nat.beq_eq] at hv
  let w₀ := msToVec (shapeFinMS (cert idx₁).1 hlt₁)
  let h := mulG (invG g₂) g₁
  have hhFace : actVec h (faceVec w₀ j₁) = faceVec w₀ j₂ := by
    dsimp [h]; rw [actVec_mulG, hFaceEq, actVec_invG_left]
  have hj₁N : j₁.1 ∈ (cert idx₁).1.activeParts := by
    rw [← shapeFinActive_map_val _ hlt₁]; exact List.mem_map_of_mem hj₁
  have hj₂N : j₂.1 ∈ (cert idx₁).1.activeParts := by
    rw [← shapeFinActive_map_val _ hlt₁]; exact List.mem_map_of_mem hj₂
  rcases witnessedFaceCodes_spec _ _ _ hv.1.1.1 j₁.1 hj₁N with ⟨hw₁, hmem_w₁⟩
  have hloop := (all16_eq_true_iff _).mp ((all15_eq_true_iff _).mp hv.2 h.1) h.2
  simp only [Bool.and_eq_true] at hloop
  have hall_wit := List.all_eq_true.mp hloop.2 _ hmem_w₁
  simp only [Bool.and_eq_true] at hall_wit
  have hf1_eq_f2 :
      octCodeList ((cert idx₁).1.toMS.map (aglActFast h.1.1 h.2.1)) -
        octSlot (aglActFast h.1.1 h.2.1 j₁.1) =
        octCodeList (cert idx₁).1.toMS - octSlot j₂.1 := by
    rw [← shapeFinMS_map_val _ hlt₁, octCode_map_aglActFast, octCodeList_map_val]
    change octCodeVec (actVec h w₀) - octSlot (aglActIdx h j₁).1 = octCodeVec w₀ - octSlot j₂.1
    have hpos₁ : 1 ≤ actVec h w₀ (aglActIdx h j₁) := by
      rw [actVec_apply_actIdx]
      exact ((pos_msToVec_iff_mem_shapeFinActive _ hnd₁ hlt₁ j₁).mpr hj₁).2
    have hpos₂ : 1 ≤ w₀ j₂ :=
      ((pos_msToVec_iff_mem_shapeFinActive _ hnd₁ hlt₁ j₂).mpr hj₂).2
    rw [← octCodeVec_faceVec hpos₁, ← octCodeVec_faceVec hpos₂, faceVec_actVec, hhFace]
  have hp₂_mem : (j₂.1, octCodeList (cert idx₁).1.toMS - octSlot j₂.1) ∈
      (cert idx₁).1.activeParts.map (fun j => (j, octCodeList (cert idx₁).1.toMS - octSlot j)) :=
    List.mem_map_of_mem hj₂N
  rcases checkFaceMatch_spec _ _ _ _ hall_wit.2 _ hp₂_mem hf1_eq_f2 with ⟨hsame, hjEqN⟩
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hsame
  have hhw : actVec h w₀ = w₀ := by
    apply (octCodeVec_eq_iff (actVec_lt8_of_shape _ hlt₁ h)
      (by simpa [actVec_idG] using actVec_lt8_of_shape _ hlt₁ idG)).mp
    have hc := hsame.1
    rwa [← shapeFinMS_map_val _ hlt₁, octCode_map_aglActFast, octCodeList_map_val] at hc
  have hgw : actVec g₁ w₀ = actVec g₂ w₀ := by
    calc actVec g₁ w₀ = actVec g₂ (actVec h w₀) := by
          dsimp [h]; rw [← actVec_mulG, ← mulG_assoc, mulG_invG_right, mulG_idG_left]
      _ = actVec g₂ w₀ := by rw [hhw]
  have hhi0 : aglActIdx h (shapeFinI0 (cert idx₁).1 hlt₁) = shapeFinI0 (cert idx₁).1 hlt₁ :=
    Fin.ext hsame.2
  have hgi0 : aglActIdx g₁ (shapeFinI0 (cert idx₁).1 hlt₁) =
      aglActIdx g₂ (shapeFinI0 (cert idx₁).1 hlt₁) := by
    have := congrArg (aglActIdx g₂) hhi0
    dsimp [h] at this
    rwa [← aglActIdx_mulG, ← mulG_assoc, mulG_invG_right, mulG_idG_left] at this
  have hhj : aglActIdx h j₁ = j₂ := Fin.ext hjEqN
  have hgj : aglActIdx g₁ j₁ = aglActIdx g₂ j₂ := by
    have := congrArg (aglActIdx g₂) hhj
    dsimp [h] at this
    rwa [← aglActIdx_mulG, ← mulG_assoc, mulG_invG_right, mulG_idG_left] at this
  exact ⟨rfl, congrArg octCodeVec hgw, hgi0, hgj⟩

private def d5Pair (q : ℕ) (p : ℕ × Fin 32) : Finset (Finset (Fin 32 × Fin q)) :=
  templateSet q (decodeOct p.1)

private def actSetPair (p : ℕ × Fin 32) : Finset (Fin 32) :=
  (Finset.univ.erase p.2).filter (fun j' => 1 ≤ decodeOct p.1 j')

private def hPair {q : ℕ} (hq : 1 ≤ q) (p : ℕ × Fin 32) : Finset (Finset (Fin 32 × Fin q)) :=
  (actSetPair p).biUnion (fun j' => coveredFaceSetAt hq (decodeOct p.1) j')

private def d5Orb (q : ℕ) {K : ℕ} (cert : Fin K → TemplateShapeNat × List (ℕ × ℕ))
    (hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true) (idx : Fin K) :
    Finset (Finset (Fin 32 × Fin q)) :=
  (orbCodePairs (cert idx).1 (cert_allParts_lt32 (hall_valid idx))).biUnion (d5Pair q)

private def hOrb {q : ℕ} (hq : 1 ≤ q) {K : ℕ} (cert : Fin K → TemplateShapeNat × List (ℕ × ℕ))
    (hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true) (idx : Fin K) :
    Finset (Finset (Fin 32 × Fin q)) :=
  (orbCodePairs (cert idx).1 (cert_allParts_lt32 (hall_valid idx))).biUnion (hPair hq)

private def d5Total (q : ℕ) {K : ℕ} (cert : Fin K → TemplateShapeNat × List (ℕ × ℕ))
    (hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true) :
    Finset (Finset (Fin 32 × Fin q)) :=
  Finset.univ.biUnion (d5Orb q cert hall_valid)

private def hTotal {q : ℕ} (hq : 1 ≤ q) {K : ℕ}
    (cert : Fin K → TemplateShapeNat × List (ℕ × ℕ))
    (hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true) :
    Finset (Finset (Fin 32 × Fin q)) :=
  Finset.univ.biUnion (hOrb hq cert hall_valid)

private lemma mem_d5Total_iff {q : ℕ} {K : ℕ}
    {cert : Fin K → TemplateShapeNat × List (ℕ × ℕ)}
    {hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true}
    {A : Finset (Fin 32 × Fin q)} :
    A ∈ d5Total q cert hall_valid ↔
      ∃ idx : Fin K, ∃ p ∈ orbCodePairs (cert idx).1 (cert_allParts_lt32 (hall_valid idx)),
        A ∈ d5Pair q p := by
  simp only [d5Total, d5Orb, Finset.mem_biUnion, Finset.mem_univ, true_and]

private lemma mem_hTotal_iff {q : ℕ} {hq : 1 ≤ q} {K : ℕ}
    {cert : Fin K → TemplateShapeNat × List (ℕ × ℕ)}
    {hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true}
    {e : Finset (Fin 32 × Fin q)} :
    e ∈ hTotal hq cert hall_valid ↔
      ∃ idx : Fin K, ∃ p ∈ orbCodePairs (cert idx).1 (cert_allParts_lt32 (hall_valid idx)),
        ∃ j' ∈ actSetPair p, e ∈ coveredFaceSetAt hq (decodeOct p.1) j' := by
  simp only [hTotal, hOrb, hPair, Finset.mem_biUnion, Finset.mem_univ, true_and]

private lemma mem_d5Orb_iff {q : ℕ} {K : ℕ}
    {cert : Fin K → TemplateShapeNat × List (ℕ × ℕ)}
    {hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true}
    {idx : Fin K} {A : Finset (Fin 32 × Fin q)} :
    A ∈ d5Orb q cert hall_valid idx ↔
      ∃ p ∈ orbCodePairs (cert idx).1 (cert_allParts_lt32 (hall_valid idx)), A ∈ d5Pair q p := by
  simp only [d5Orb, Finset.mem_biUnion]

private lemma mem_hPair_iff {q : ℕ} {hq : 1 ≤ q} {p : ℕ × Fin 32}
    {e : Finset (Fin 32 × Fin q)} :
    e ∈ hPair hq p ↔ ∃ j' ∈ actSetPair p, e ∈ coveredFaceSetAt hq (decodeOct p.1) j' := by
  simp only [hPair, Finset.mem_biUnion]

private lemma mem_hOrb_iff {q : ℕ} {hq : 1 ≤ q} {K : ℕ}
    {cert : Fin K → TemplateShapeNat × List (ℕ × ℕ)}
    {hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true}
    {idx : Fin K} {e : Finset (Fin 32 × Fin q)} :
    e ∈ hOrb hq cert hall_valid idx ↔
      ∃ p ∈ orbCodePairs (cert idx).1 (cert_allParts_lt32 (hall_valid idx)),
        ∃ j' ∈ actSetPair p, e ∈ coveredFaceSetAt hq (decodeOct p.1) j' := by
  simp only [hOrb, hPair, Finset.mem_biUnion]

private lemma orb_pair_decode {c : TemplateShapeNat × List (ℕ × ℕ)}
    (hv : validSingleCert c = true) {p : ℕ × Fin 32}
    (hp : p ∈ orbCodePairs c.1 (cert_allParts_lt32 hv)) :
    ∃ g : Fin 15 × Fin 16,
      p.1 = octCodeVec (actVec g (msToVec (shapeFinMS c.1 (cert_allParts_lt32 hv)))) ∧
      decodeOct p.1 = actVec g (msToVec (shapeFinMS c.1 (cert_allParts_lt32 hv))) ∧
      p.2 = aglActIdx g (shapeFinI0 c.1 (cert_allParts_lt32 hv)) := by
  rcases Finset.mem_image.mp hp with ⟨g, -, rfl⟩
  exact ⟨g, rfl, decodeOct_octCodeVec (actVec_lt8_of_shape _ (cert_allParts_lt32 hv) g), rfl⟩

attribute [local irreducible] orbCodePairs

private lemma mem_actSetPair_iff {c : TemplateShapeNat × List (ℕ × ℕ)}
    (hv : validSingleCert c = true) {g : Fin 15 × Fin 16} {p : ℕ × Fin 32}
    (hdec : decodeOct p.1 = actVec g (msToVec (shapeFinMS c.1 (cert_allParts_lt32 hv))))
    (hp2 : p.2 = aglActIdx g (shapeFinI0 c.1 (cert_allParts_lt32 hv))) (j' : Fin 32) :
    j' ∈ actSetPair p ↔
      ∃ j ∈ shapeFinActive c.1 (cert_allParts_lt32 hv), aglActIdx g j = j' := by
  dsimp [actSetPair]
  rw [Finset.mem_filter, Finset.mem_erase, and_iff_left (Finset.mem_univ j'), hdec, hp2]
  constructor
  · rintro ⟨hne, hpos⟩
    let j := aglActIdx (invG g) j'
    have hj_eq : aglActIdx g j = j' := aglActIdx_invG_right g j'
    refine ⟨j, ?_, hj_eq⟩
    apply (pos_msToVec_iff_mem_shapeFinActive _ (cert_allParts_nodup hv)
      (cert_allParts_lt32 hv) j).mp
    refine ⟨fun hEq => hne (by rw [← hj_eq, hEq]), ?_⟩
    rw [← hj_eq, actVec_apply_actIdx] at hpos
    exact hpos
  · rintro ⟨j, hj, rfl⟩
    rcases (pos_msToVec_iff_mem_shapeFinActive _ (cert_allParts_nodup hv)
      (cert_allParts_lt32 hv) j).mpr hj with ⟨hne, hpos⟩
    exact ⟨fun hEq => hne (aglActIdx_injective g hEq), by rwa [actVec_apply_actIdx]⟩

private lemma hTotal_isGiraud {q : ℕ} (hq : 1 ≤ q) {K : ℕ}
    (cert : Fin K → TemplateShapeNat × List (ℕ × ℕ))
    (hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true)
    {e : Finset (Fin 32 × Fin q)} (he : e ∈ hTotal hq cert hall_valid) :
    isGiraudVec (occVec e) = true := by
  rcases mem_hTotal_iff.mp he with ⟨idx, p, hp, j', hj', heCov⟩
  rcases orb_pair_decode (hall_valid idx) hp with ⟨g, -, hdec, hp2⟩
  rcases (mem_actSetPair_iff (hall_valid idx) hdec hp2 j').mp hj' with ⟨j, hj, rfl⟩
  have hocc : occVec e =
      actVec g (faceVec (msToVec (shapeFinMS (cert idx).1
        (cert_allParts_lt32 (hall_valid idx)))) j) := by
    rw [(Finset.mem_filter.mp heCov).2.1, hdec, faceVec_actVec]
  rw [hocc, isGiraudVec_actVec]
  have hv := hall_valid idx
  dsimp [validSingleCert] at hv
  simp only [Bool.and_eq_true, Nat.beq_eq] at hv
  have hjN : j.1 ∈ (cert idx).1.activeParts := by
    rw [← shapeFinActive_map_val _ (cert_allParts_lt32 (hall_valid idx))]
    exact List.mem_map_of_mem hj
  rcases witnessedFaceCodes_spec _ _ _ hv.1.1.1 j.1 hjN with ⟨hw, hmem_w⟩
  have hgir := List.all_eq_true.mp hv.1.2 _ hmem_w
  dsimp at hgir
  have hj_in_ms : j ∈ shapeFinMS (cert idx).1 (cert_allParts_lt32 (hall_valid idx)) := by
    rw [← List.mem_map_of_injective Fin.val_injective, shapeFinMS_map_val]
    exact activeParts_sub_toMS _ j.1 hjN
  rw [← msToVec_eraseOne hj_in_ms, ← isGiraudList_map_val, map_val_eraseOne,
    shapeFinMS_map_val]
  exact hgir

private lemma disj_d5Orb_inter {q : ℕ} {K : ℕ}
    (cert : Fin K → TemplateShapeNat × List (ℕ × ℕ))
    (hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true)
    (hw_inj : Function.Injective (fun idx : Fin K => octCodeList (cert idx).1.toMS))
    {idx₁ idx₂ : Fin K} (hne : idx₁ ≠ idx₂) :
    Disjoint (d5Orb q cert hall_valid idx₁) (d5Orb q cert hall_valid idx₂) := by
  rw [Finset.disjoint_left]
  intro A hA₁ hA₂
  rcases mem_d5Orb_iff.mp hA₁ with ⟨p₁, hp₁, hAp₁⟩
  rcases mem_d5Orb_iff.mp hA₂ with ⟨p₂, hp₂, hAp₂⟩
  rcases orb_pair_decode (hall_valid idx₁) hp₁ with ⟨g₁, -, hdec₁, -⟩
  rcases orb_pair_decode (hall_valid idx₂) hp₂ with ⟨g₂, -, hdec₂, -⟩
  have hocc₁ := (Finset.mem_filter.mp hAp₁).2.1
  have hocc₂ := (Finset.mem_filter.mp hAp₂).2.1
  rw [hdec₁] at hocc₁; rw [hdec₂] at hocc₂
  exact cert_vec_ne_of_ne hall_valid hw_inj g₁ g₂ hne (hocc₁.symm.trans hocc₂)

private lemma disj_d5Pair_intra {q : ℕ} {c : TemplateShapeNat × List (ℕ × ℕ)}
    (hv : validSingleCert c = true)
    {p₁ : ℕ × Fin 32} (hp₁ : p₁ ∈ orbCodePairs c.1 (cert_allParts_lt32 hv))
    {p₂ : ℕ × Fin 32} (hp₂ : p₂ ∈ orbCodePairs c.1 (cert_allParts_lt32 hv))
    (hne : p₁ ≠ p₂) :
    Disjoint (d5Pair q p₁) (d5Pair q p₂) := by
  rw [Finset.disjoint_left]
  intro A hA₁ hA₂
  rcases orb_pair_decode hv hp₁ with ⟨g₁, hp₁1, hdec₁, hp₁2⟩
  rcases orb_pair_decode hv hp₂ with ⟨g₂, hp₂1, hdec₂, hp₂2⟩
  have hocc₁ := (Finset.mem_filter.mp hA₁).2.1
  have hocc₂ := (Finset.mem_filter.mp hA₂).2.1
  have hvecEq : actVec g₁ (msToVec (shapeFinMS c.1 (cert_allParts_lt32 hv))) =
      actVec g₂ (msToVec (shapeFinMS c.1 (cert_allParts_lt32 hv))) := by
    rw [← hdec₁, ← hdec₂, ← hocc₁, ← hocc₂]
  have hcEq : p₁.1 = p₂.1 := by rw [hp₁1, hp₂1, hvecEq]
  have hv' := hv
  dsimp [validSingleCert] at hv'
  simp only [Bool.and_eq_true] at hv'
  let h := mulG (invG g₂) g₁
  have hhw : actVec h (msToVec (shapeFinMS c.1 (cert_allParts_lt32 hv))) =
      msToVec (shapeFinMS c.1 (cert_allParts_lt32 hv)) := by
    dsimp [h]; rw [actVec_mulG, hvecEq, actVec_invG_left]
  have hh := (all16_eq_true_iff _).mp ((all15_eq_true_iff _).mp hv'.2 h.1) h.2
  simp only [Bool.and_eq_true] at hh
  have himp := hh.1.2
  have hcode : Nat.beq
      (octCodeList (c.1.toMS.map (aglActFast h.1.1 h.2.1)))
      (octCodeList c.1.toMS) = true := by
    rw [Nat.beq_eq, ← shapeFinMS_map_val _ (cert_allParts_lt32 hv), octCode_map_aglActFast,
      octCodeList_map_val, hhw]
  rw [hcode] at himp
  have hfix : aglActIdx h (shapeFinI0 c.1 (cert_allParts_lt32 hv)) =
      shapeFinI0 c.1 (cert_allParts_lt32 hv) := by
    apply Fin.ext
    dsimp [aglActIdx, shapeFinI0]
    exact Nat.beq_eq.mp (by simpa using himp)
  have hp2Eq : p₁.2 = p₂.2 := by
    rw [hp₁2, hp₂2]
    have := congrArg (aglActIdx g₂) hfix
    dsimp [h] at this
    rwa [← aglActIdx_mulG, ← mulG_assoc, mulG_invG_right, mulG_idG_left] at this
  exact hne (Prod.ext hcEq hp2Eq)

private lemma card_d5Orb {q : ℕ} (hq : 1 ≤ q) {K : ℕ}
    (cert : Fin K → TemplateShapeNat × List (ℕ × ℕ))
    (hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true) (idx : Fin K) :
    (d5Orb q cert hall_valid idx).card = orbLenOct (cert idx).1 * (cert idx).1.polyTerm q := by
  have hlt := cert_allParts_lt32 (hall_valid idx)
  have hnd := cert_allParts_nodup (hall_valid idx)
  have hcard_pair : ∀ p ∈ orbCodePairs (cert idx).1 hlt,
      (d5Pair q p).card = (cert idx).1.polyTerm q := by
    intro p hp
    rcases orb_pair_decode (hall_valid idx) hp with ⟨g, -, hdec, -⟩
    let w₀ := msToVec (shapeFinMS (cert idx).1 hlt)
    let i₀ := shapeFinI0 (cert idx).1 hlt
    dsimp [d5Pair]
    rw [hdec]
    have hi0_one : actVec g w₀ (aglActIdx g i₀) = 1 := by
      rw [actVec_apply_actIdx]
      exact msToVec_shapeFinI0 (cert idx).1 hnd hlt
    rw [card_templateSet hq (actVec g w₀) (aglActIdx g i₀) hi0_one]
    have hreidx : ∏ i ∈ Finset.univ.erase (aglActIdx g i₀),
        Nat.choose q (actVec g w₀ i) =
        ∏ i' ∈ Finset.univ.erase i₀, Nat.choose q (w₀ i') := by
      refine Finset.prod_bij (fun i _ => aglActIdx (invG g) i)
        (fun i hi => by
          refine Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_erase.mp hi).1 ?_,
            Finset.mem_univ _⟩
          rw [← hEq, aglActIdx_invG_right])
        (fun i₁ _ i₂ _ hEq => aglActIdx_injective (invG g) hEq)
        (fun i' hi' => ⟨aglActIdx g i',
          Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_erase.mp hi').1
            (aglActIdx_injective g hEq), Finset.mem_univ _⟩,
          aglActIdx_invG_left g i'⟩)
        (fun _ _ => rfl)
    rw [hreidx]
    exact prod_choose_shapeFinMS_eq_polyTerm q (cert idx).1 hnd hlt
  dsimp [d5Orb]
  rw [Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne => disj_d5Pair_intra (hall_valid idx) hp₁ hp₂ hne),
    Finset.sum_congr rfl hcard_pair, Finset.sum_const, smul_eq_mul,
    card_orbCodePairs (cert idx) (hall_valid idx)]

private lemma card_hTotal_eq_four_mul_d5Total {q : ℕ} (hq : 1 ≤ q) {K : ℕ}
    (cert : Fin K → TemplateShapeNat × List (ℕ × ℕ))
    (hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true)
    (hw_inj : Function.Injective (fun idx : Fin K => octCodeList (cert idx).1.toMS))
    (hface_disj : ∀ idx₁ idx₂ : Fin K, idx₁ ≠ idx₂ →
      ∀ x, x ∈ localWitnessFaceCanons (cert idx₁) → x ∉ localWitnessFaceCanons (cert idx₂)) :
    (hTotal hq cert hall_valid).card = 4 * (d5Total q cert hall_valid).card := by
  have hdisj_H_inter : ∀ idx₁ ∈ (Finset.univ : Finset (Fin K)),
      ∀ idx₂ ∈ (Finset.univ : Finset (Fin K)), idx₁ ≠ idx₂ →
      Disjoint (hOrb hq cert hall_valid idx₁) (hOrb hq cert hall_valid idx₂) := by
    intro idx₁ _ idx₂ _ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases mem_hOrb_iff.mp he₁ with ⟨p₁, hp₁, j₁', hj₁', heCov₁⟩
    rcases mem_hOrb_iff.mp he₂ with ⟨p₂, hp₂, j₂', hj₂', heCov₂⟩
    rcases orb_pair_decode (hall_valid idx₁) hp₁ with ⟨g₁, -, hdec₁, hp₁2⟩
    rcases orb_pair_decode (hall_valid idx₂) hp₂ with ⟨g₂, -, hdec₂, hp₂2⟩
    rcases (mem_actSetPair_iff (hall_valid idx₁) hdec₁ hp₁2 j₁').mp hj₁' with ⟨j₁, hj₁, rfl⟩
    rcases (mem_actSetPair_iff (hall_valid idx₂) hdec₂ hp₂2 j₂').mp hj₂' with ⟨j₂, hj₂, rfl⟩
    have hocc₁ := (Finset.mem_filter.mp heCov₁).2.1
    have hocc₂ := (Finset.mem_filter.mp heCov₂).2.1
    rw [hdec₁, faceVec_actVec] at hocc₁
    rw [hdec₂, faceVec_actVec] at hocc₂
    exact hne (cert_face_rigidity hall_valid hface_disj idx₁ idx₂ g₁ g₂ j₁ j₂ hj₁ hj₂
      (hocc₁.symm.trans hocc₂)).1
  have hH_eq_4D5_orb : ∀ idx : Fin K,
      (hOrb hq cert hall_valid idx).card = 4 * (d5Orb q cert hall_valid idx).card := by
    intro idx
    have hlt := cert_allParts_lt32 (hall_valid idx)
    have hnd := cert_allParts_nodup (hall_valid idx)
    have hdisj_H_intra : ∀ p₁ ∈ orbCodePairs (cert idx).1 hlt,
        ∀ p₂ ∈ orbCodePairs (cert idx).1 hlt, p₁ ≠ p₂ →
        Disjoint (hPair hq p₁) (hPair hq p₂) := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Finset.disjoint_left]
      intro e hep₁ hep₂
      rcases mem_hPair_iff.mp hep₁ with ⟨j₁', hj₁', heCov₁⟩
      rcases mem_hPair_iff.mp hep₂ with ⟨j₂', hj₂', heCov₂⟩
      rcases orb_pair_decode (hall_valid idx) hp₁ with ⟨g₁, hp₁1, hdec₁, hp₁2⟩
      rcases orb_pair_decode (hall_valid idx) hp₂ with ⟨g₂, hp₂1, hdec₂, hp₂2⟩
      rcases (mem_actSetPair_iff (hall_valid idx) hdec₁ hp₁2 j₁').mp hj₁' with ⟨j₁, hj₁, rfl⟩
      rcases (mem_actSetPair_iff (hall_valid idx) hdec₂ hp₂2 j₂').mp hj₂' with ⟨j₂, hj₂, rfl⟩
      have hocc₁ := (Finset.mem_filter.mp heCov₁).2.1
      have hocc₂ := (Finset.mem_filter.mp heCov₂).2.1
      rw [hdec₁, faceVec_actVec] at hocc₁
      rw [hdec₂, faceVec_actVec] at hocc₂
      rcases cert_face_rigidity hall_valid hface_disj idx idx g₁ g₂ j₁ j₂ hj₁ hj₂
        (hocc₁.symm.trans hocc₂) with ⟨-, hcEq, hi0Eq, -⟩
      exact hne (Prod.ext (by rw [hp₁1, hp₂1, hcEq]) (by rw [hp₁2, hp₂2, hi0Eq]))
    have hH_pair_card : ∀ p ∈ orbCodePairs (cert idx).1 hlt,
        (hPair hq p).card = 4 * (d5Pair q p).card := by
      intro p hp
      rcases orb_pair_decode (hall_valid idx) hp with ⟨g, -, hdec, hp2⟩
      have hdisj_j : ∀ j₁' ∈ actSetPair p, ∀ j₂' ∈ actSetPair p, j₁' ≠ j₂' →
          Disjoint (coveredFaceSetAt hq (decodeOct p.1) j₁')
            (coveredFaceSetAt hq (decodeOct p.1) j₂') := by
        intro j₁' hj₁' j₂' hj₂' hne
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rcases (mem_actSetPair_iff (hall_valid idx) hdec hp2 j₁').mp hj₁' with ⟨j₁, hj₁, rfl⟩
        rcases (mem_actSetPair_iff (hall_valid idx) hdec hp2 j₂').mp hj₂' with ⟨j₂, hj₂, rfl⟩
        have hocc₁ := (Finset.mem_filter.mp he₁).2.1
        have hocc₂ := (Finset.mem_filter.mp he₂).2.1
        rw [hdec, faceVec_actVec] at hocc₁ hocc₂
        exact hne (cert_face_rigidity hall_valid hface_disj idx idx g g j₁ j₂ hj₁ hj₂
          (hocc₁.symm.trans hocc₂)).2.2.2
      dsimp [hPair, d5Pair]
      rw [Finset.card_biUnion hdisj_j]
      have hpt : ∀ j' ∈ actSetPair p,
          (coveredFaceSetAt hq (decodeOct p.1) j').card =
            decodeOct p.1 j' * (templateSet q (decodeOct p.1)).card := by
        intro j' hj'
        exact card_coveredFaceSetAt hq (decodeOct p.1) j' (Finset.mem_filter.mp hj').2
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
      congr 1
      have hsum_er : ∑ j' ∈ actSetPair p, decodeOct p.1 j' =
          ∑ j' ∈ Finset.univ.erase p.2, decodeOct p.1 j' := by
        have hfilt : actSetPair p =
            (Finset.univ.erase p.2).filter (fun j' => decodeOct p.1 j' ≠ 0) := by
          dsimp [actSetPair]
          refine Finset.filter_congr (fun j' _ => ?_)
          omega
        rw [hfilt]
        exact Finset.sum_filter_of_ne (fun _ _ hnz => hnz)
      rw [hsum_er]
      have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 32))
        (decodeOct p.1) (Finset.mem_univ p.2)
      have hp2_val : decodeOct p.1 p.2 = 1 := by
        rw [hdec, hp2, actVec_apply_actIdx]
        exact msToVec_shapeFinI0 _ hnd hlt
      have hall_sum : ∑ i : Fin 32, decodeOct p.1 i = 5 := by
        rw [hdec, ← msToVec_map_aglActIdx, sum_msToVec, List.length_map, shapeFinMS_length]
      omega
    dsimp [hOrb, d5Orb]
    rw [Finset.card_biUnion hdisj_H_intra,
      Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne =>
        disj_d5Pair_intra (hall_valid idx) hp₁ hp₂ hne),
      Finset.sum_congr rfl hH_pair_card, ← Finset.mul_sum]
  dsimp [hTotal, d5Total]
  rw [Finset.card_biUnion hdisj_H_inter,
    Finset.card_biUnion (fun idx₁ _ idx₂ _ hne =>
      disj_d5Orb_inter cert hall_valid hw_inj hne),
    Finset.sum_congr rfl (fun idx _ => hH_eq_4D5_orb idx), ← Finset.mul_sum]

private theorem exists_walsh_cover_of_cert_family (q : ℕ) (hq : 1 ≤ q)
    (K : ℕ) (cert : Fin K → TemplateShapeNat × List (ℕ × ℕ))
    (hall_valid : ∀ idx : Fin K, validSingleCert (cert idx) = true)
    (hw_inj : Function.Injective (fun idx : Fin K => octCodeList (cert idx).1.toMS))
    (hface_disj : ∀ idx₁ idx₂ : Fin K, idx₁ ≠ idx₂ →
      ∀ x, x ∈ localWitnessFaceCanons (cert idx₁) → x ∉ localWitnessFaceCanons (cert idx₂)) :
    ∃ (H D5 : Finset (Finset (Fin 32 × Fin q))),
      (∀ e ∈ H, e.card = 4) ∧
      (∀ A ∈ D5, A.card = 5) ∧
      (∀ U : Finset (Fin 32 × Fin q), U.card = 5 → ∃ v ∈ U, U.erase v ∉ H) ∧
      (∀ e ∈ H, ∃ A ∈ D5, e ⊆ A) ∧
      D5.card = ∑ idx : Fin K, orbLenOct (cert idx).1 * (cert idx).1.polyTerm q ∧
      H.card = 4 * D5.card := by
  refine ⟨hTotal hq cert hall_valid, d5Total q cert hall_valid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_hTotal_iff.mp he with ⟨idx, p, hp, j', hj', heCov⟩
    rcases orb_pair_decode (hall_valid idx) hp with ⟨g, -, hdec, hp2⟩
    rcases (mem_actSetPair_iff (hall_valid idx) hdec hp2 j').mp hj' with ⟨j, hj, rfl⟩
    have hj_in_ms : j ∈ shapeFinMS (cert idx).1 (cert_allParts_lt32 (hall_valid idx)) := by
      rw [← List.mem_map_of_injective Fin.val_injective, shapeFinMS_map_val]
      exact activeParts_sub_toMS _ j.1 (by
        rw [← shapeFinActive_map_val _ (cert_allParts_lt32 (hall_valid idx))]
        exact List.mem_map_of_mem hj)
    rw [card_eq_sum_occVec, (Finset.mem_filter.mp heCov).2.1, hdec, faceVec_actVec,
      ← msToVec_eraseOne hj_in_ms, ← msToVec_map_aglActIdx, sum_msToVec, List.length_map,
      length_eraseOne hj_in_ms, shapeFinMS_length]
  · intro A hA
    rcases mem_d5Total_iff.mp hA with ⟨idx, p, hp, hAPair⟩
    rcases orb_pair_decode (hall_valid idx) hp with ⟨g, -, hdec, -⟩
    rw [card_eq_sum_occVec, (Finset.mem_filter.mp hAPair).2.1, hdec,
      ← msToVec_map_aglActIdx, sum_msToVec, List.length_map, shapeFinMS_length]
  · intro U hU
    have hsum : ∑ i : Fin 32, occVec U i = 5 := (card_eq_sum_occVec U).symm.trans hU
    rcases exists_face_not_isGiraudVec (occVec U) hsum with ⟨j, hj, hfalse⟩
    rcases Finset.card_pos.mp (show 0 < (partFiber U j).card by exact hj) with ⟨y, hy⟩
    have hjyU : (j, y) ∈ U := mem_partFiber.mp hy
    refine ⟨(j, y), hjyU, ?_⟩
    intro hmemH
    have hgir := hTotal_isGiraud hq cert hall_valid hmemH
    rw [occVec_erase_of_mem hjyU] at hgir
    change isGiraudVec (faceVec (occVec U) j) = true at hgir
    rw [hfalse] at hgir; cases hgir
  · intro e he
    rcases mem_hTotal_iff.mp he with ⟨idx, p, hp, j', hj', heCov⟩
    have hpos : 1 ≤ decodeOct p.1 j' := (Finset.mem_filter.mp hj').2
    rcases mem_templateSet_insert_complResidue hq hpos heCov with ⟨hins, hsub⟩
    exact ⟨insert (j', complResidue hq (coordSum e)) e,
      mem_d5Total_iff.mpr ⟨idx, p, hp, hins⟩, hsub⟩
  · dsimp [d5Total]
    rw [Finset.card_biUnion (fun idx₁ _ idx₂ _ hne =>
        disj_d5Orb_inter cert hall_valid hw_inj hne),
      Finset.sum_congr rfl (fun idx _ => card_d5Orb hq cert hall_valid idx)]
  · exact card_hTotal_eq_four_mul_d5Total hq cert hall_valid hw_inj hface_disj

private lemma sum_fin_get_eq_list_sum {α : Type*} (L : List α) (F : α → ℕ) :
    (∑ idx : Fin L.length, F (L.get idx)) = (L.map F).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

private lemma map_nodup_get_injective {α β : Type*} {L : List α} {f : α → β}
    (hnd : (L.map f).Nodup) : Function.Injective (fun idx : Fin L.length => f (L.get idx)) := by
  induction L with
  | nil => intro idx; exact Fin.elim0 idx
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
    dsimp [List.get] at hEq
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b' =>
        change f hd = f (tl.get ⟨b', Nat.lt_of_succ_lt_succ hb⟩) at hEq
        have hmem : f (tl.get ⟨b', Nat.lt_of_succ_lt_succ hb⟩) ∈ tl.map f :=
          List.mem_map_of_mem (List.get_mem tl _)
        rw [← hEq] at hmem
        exact False.elim (hnd.1 hmem)
    | succ a' =>
      cases b with
      | zero =>
        change f (tl.get ⟨a', Nat.lt_of_succ_lt_succ ha⟩) = f hd at hEq
        have hmem : f (tl.get ⟨a', Nat.lt_of_succ_lt_succ ha⟩) ∈ tl.map f :=
          List.mem_map_of_mem (List.get_mem tl _)
        rw [hEq] at hmem
        exact False.elim (hnd.1 hmem)
      | succ b' =>
        dsimp at hEq
        have hsub := ih hnd.2 (a₁ := ⟨a', Nat.lt_of_succ_lt_succ ha⟩)
          (a₂ := ⟨b', Nat.lt_of_succ_lt_succ hb⟩) hEq
        exact Fin.ext (Nat.succ_inj.mpr (congrArg Fin.val hsub))

private lemma flatMapList_nodup_disjoint {α β : Type*} {L : List α} {f : α → List β}
    (hnd : (flatMapList f L).Nodup) :
    ∀ (idx₁ idx₂ : Fin L.length), idx₁ ≠ idx₂ →
      ∀ x, x ∈ f (L.get idx₁) → x ∉ f (L.get idx₂) := by
  have hlt : ∀ (L' : List α), (flatMapList f L').Nodup →
      ∀ (a b : ℕ) (ha : a < L'.length) (hb : b < L'.length), a < b →
      ∀ x, x ∈ f (L'.get ⟨a, ha⟩) → x ∉ f (L'.get ⟨b, hb⟩) := by
    intro L'
    induction L' with
    | nil => intro _ a _ ha; dsimp at ha; omega
    | cons hd tl ih =>
      intro hnd' a b ha hb hab x hxa hxb
      dsimp [flatMapList] at hnd'
      rw [List.nodup_append] at hnd'
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          have hxb_tl : x ∈ flatMapList f tl :=
            mem_flatMapList.mpr ⟨tl.get ⟨b', Nat.lt_of_succ_lt_succ hb⟩,
              List.get_mem tl _, hxb⟩
          exact hnd'.2.2 x hxa x hxb_tl rfl
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          exact ih hnd'.2.1 a' b' (Nat.lt_of_succ_lt_succ ha)
            (Nat.lt_of_succ_lt_succ hb) (by omega) x hxa hxb
  intro ⟨a, ha⟩ ⟨b, hb⟩ hne x hxa hxb
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h12 | h21
  · exact hlt L hnd a b ha hb h12 x hxa hxb
  · exact hlt L hnd b a hb ha h21 x hxb hxa

/-- Master `32 × q` grid construction: for every `1 ≤ q`, there exist a `K_5^{(4)}`-free
`4`-uniform hypergraph `H` and a covering `5`-uniform family `D5` on `Fin 32 × Fin q` such that
`D5.card = 272 C(q, 4) + 240 q C(q, 3) + 120 C(q, 2)^2 + 3600 q^2 C(q, 2) + 5500 q^4`
and `H.card = 4 * D5.card`. -/
theorem exists_giraud_walsh_cover_grid (q : ℕ) (hq : 1 ≤ q) :
    ∃ (H D5 : Finset (Finset (Fin 32 × Fin q))),
      (∀ e ∈ H, e.card = 4) ∧
      (∀ A ∈ D5, A.card = 5) ∧
      (∀ U : Finset (Fin 32 × Fin q), U.card = 5 → ∃ v ∈ U, U.erase v ∉ H) ∧
      (∀ e ∈ H, ∃ A ∈ D5, e ⊆ A) ∧
      D5.card =
        272 * Nat.choose q 4 +
        240 * (q * Nat.choose q 3) +
        120 * (Nat.choose q 2) ^ 2 +
        3600 * (q ^ 2 * Nat.choose q 2) +
        5500 * q ^ 4 ∧
      H.card = 4 * D5.card := by
  have hall_valid : ∀ idx : Fin giraud63Certs.length,
      validSingleCert (giraud63Certs.get idx) = true := fun idx =>
    List.all_eq_true.mp validCerts_all _ (List.get_mem giraud63Certs idx)
  have hw_inj := map_nodup_get_injective (nodup_of_isStrictlyIncNat strictlyInc_wCodes)
  have hface_disj := flatMapList_nodup_disjoint (nodup_of_mergeSort_strictlyInc strictlyInc_faceCanons)
  rcases exists_walsh_cover_of_cert_family q hq giraud63Certs.length giraud63Certs.get
      hall_valid hw_inj hface_disj with
    ⟨H, D5, hH4, hD5, hFree, hCov, hD5_card, hH_card⟩
  refine ⟨H, D5, hH4, hD5, hFree, hCov, ?_, hH_card⟩
  rw [hD5_card, sum_fin_get_eq_list_sum giraud63Certs (fun c => orbLenOct c.1 * c.1.polyTerm q),
    ← sum_orbLen_polyTerm q]
  dsimp [giraud63OrbitsNat]
  rw [List.map_map]
  rfl

/-- **Exact all-`n` polynomial upper bound (additive form)**: for every `n : ℕ`,
`γ(F_5(S_n)) + 816 C(n/32, 4) + 720 (n/32) C(n/32, 3) + 360 C(n/32, 2)^2 + 10800 (n/32)^2 C(n/32, 2) + 16500 (n/32)^4 ≤ C(n, 4)`. -/
theorem dominationNumber_tokenGraph_star_5_add_le_aux (n : ℕ) :
    dominationNumber (tokenGraph (starGraph n) 5) +
      (816 * Nat.choose (n / 32) 4 +
       720 * ((n / 32) * Nat.choose (n / 32) 3) +
       360 * (Nat.choose (n / 32) 2) ^ 2 +
       10800 * ((n / 32) ^ 2 * Nat.choose (n / 32) 2) +
       16500 * (n / 32) ^ 4) ≤
      Nat.choose n 4 := by
  let q := n / 32
  have h32q : 32 * q ≤ n := Nat.mul_div_le n 32
  by_cases hq : 1 ≤ q
  · rcases exists_giraud_walsh_cover_grid q hq with
      ⟨H, D5, hH4, hD5, hFree, hCov, hD5_card, hH_card⟩
    have hmain := dominationNumber_tokenGraph_star_add_le_of_embedded_cover
      (n := n) (k := 5) (by omega) (gridToFinEmbedding h32q)
      H D5 hH4 hD5 hFree hCov
    change dominationNumber (tokenGraph (starGraph n) 5) + H.card ≤
      Nat.choose n 4 + D5.card at hmain
    rw [hH_card, hD5_card] at hmain
    dsimp [q] at hmain
    omega
  · have hq0 : q = 0 := by omega
    have htriv := dominationNumber_tokenGraph_star_add_le_of_embedded_cover
      (n := n) (k := 5) (by omega) (gridToFinEmbedding h32q)
      ∅ ∅ (by simp) (by simp)
      (fun U hU => by
        rcases Finset.card_pos.mp (show 0 < U.card by omega) with ⟨v, hv⟩
        exact ⟨v, hv, by simp⟩)
      (by simp)
    change dominationNumber (tokenGraph (starGraph n) 5) + _ ≤ _
    rw [show n / 32 = q from rfl, hq0]
    simpa using htriv

/-- **Exact all-`n` polynomial upper bound (subtracted form)** on `γ(F_5(S_n))`. -/
theorem dominationNumber_tokenGraph_star_5_le_aux (n : ℕ) :
    dominationNumber (tokenGraph (starGraph n) 5) ≤
      Nat.choose n 4 -
      (816 * Nat.choose (n / 32) 4 +
       720 * ((n / 32) * Nat.choose (n / 32) 3) +
       360 * (Nat.choose (n / 32) 2) ^ 2 +
       10800 * ((n / 32) ^ 2 * Nat.choose (n / 32) 2) +
       16500 * (n / 32) ^ 4) := by
  have h := dominationNumber_tokenGraph_star_5_add_le_aux n
  omega

/-- **Standalone pure-Mathlib `Finset` existence theorem** for `5`-token domination on `S_n`
(`Option (Fin n)` with center `none`), referencing zero project-specific graph definitions in
its statement. -/
theorem exists_star_5_token_dominating_finset_le_aux (n : ℕ) :
    ∃ 𝒟 : Finset (Finset (Option (Fin n))),
      (∀ S ∈ 𝒟, S.card = 5) ∧
      (∀ T : Finset (Option (Fin n)), T.card = 5 →
        T ∈ 𝒟 ∨ ∃ S ∈ 𝒟, (symmDiff T S).card = 2 ∧ (none : Option (Fin n)) ∈ symmDiff T S) ∧
      𝒟.card ≤
        Nat.choose n 4 -
        (816 * Nat.choose (n / 32) 4 +
         720 * ((n / 32) * Nat.choose (n / 32) 3) +
         360 * (Nat.choose (n / 32) 2) ^ 2 +
         10800 * ((n / 32) ^ 2 * Nat.choose (n / 32) 2) +
         16500 * (n / 32) ^ 4) :=
  exists_star_token_dominating_finset_le (dominationNumber_tokenGraph_star_5_le_aux n)

private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      change 2 * Nat.choose ((k + 1) + 1) 2 = (k + 2) * (k + 1)
      have ih' : 2 * Nat.choose (k + 1) 2 = (k + 1) * k := ih
      calc 2 * Nat.choose ((k + 1) + 1) 2
          = 2 * Nat.choose (k + 1) 2 + 2 * Nat.choose (k + 1) 1 := by
              rw [Nat.choose_succ_succ]; ring
        _ = (k + 1) * k + 2 * (k + 1) := by rw [ih', Nat.choose_one_right]
        _ = (k + 2) * (k + 1) := by ring

private lemma six_mul_choose_three (m : ℕ) :
    6 * Nat.choose m 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      cases m' with
      | zero => rfl
      | succ k =>
        change 6 * Nat.choose ((k + 2) + 1) 3 = (k + 3) * (k + 2) * (k + 1)
        have ih' : 6 * Nat.choose (k + 2) 3 = (k + 2) * (k + 1) * k := ih
        have h2 : 2 * Nat.choose (k + 2) 2 = (k + 2) * (k + 1) := two_mul_choose_two (k + 2)
        calc 6 * Nat.choose ((k + 2) + 1) 3
            = 6 * Nat.choose (k + 2) 3 + 3 * (2 * Nat.choose (k + 2) 2) := by
                rw [Nat.choose_succ_succ]; ring
          _ = (k + 2) * (k + 1) * k + 3 * ((k + 2) * (k + 1)) := by
                rw [ih', h2]
          _ = (k + 3) * (k + 2) * (k + 1) := by ring

private lemma twentyFour_mul_choose_four (m : ℕ) :
    24 * Nat.choose m 4 = m * (m - 1) * (m - 2) * (m - 3) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      cases m' with
      | zero => rfl
      | succ m2 =>
        cases m2 with
        | zero => rfl
        | succ k =>
          change 24 * Nat.choose ((k + 3) + 1) 4 = (k + 4) * (k + 3) * (k + 2) * (k + 1)
          have ih' : 24 * Nat.choose (k + 3) 4 = (k + 3) * (k + 2) * (k + 1) * k := ih
          have h3 : 6 * Nat.choose (k + 3) 3 = (k + 3) * (k + 2) * (k + 1) :=
            six_mul_choose_three (k + 3)
          calc 24 * Nat.choose ((k + 3) + 1) 4
              = 24 * Nat.choose (k + 3) 4 + 4 * (6 * Nat.choose (k + 3) 3) := by
                  rw [Nat.choose_succ_succ]; ring
            _ = (k + 3) * (k + 2) * (k + 1) * k + 4 * ((k + 3) * (k + 2) * (k + 1)) := by
                  rw [ih', h3]
            _ = (k + 4) * (k + 3) * (k + 2) * (k + 1) := by ring

private lemma key_domination_5_scaled_bound {n : ℕ} (hn : 96 ≤ n) :
    24576 * dominationNumber (tokenGraph (starGraph n) 5) ≤
      505 * (24 * Nat.choose n 4) + 68964 * n ^ 3 := by
  let q := n / 32
  have hq3 : 3 ≤ q := by dsimp only [q]; omega
  have hmain := dominationNumber_tokenGraph_star_5_add_le_aux n
  have hmainZ : (dominationNumber (tokenGraph (starGraph n) 5) : ℤ) +
      (816 * (Nat.choose q 4 : ℤ) +
       720 * ((q : ℤ) * (Nat.choose q 3 : ℤ)) +
       360 * (Nat.choose q 2 : ℤ) ^ 2 +
       10800 * ((q : ℤ) ^ 2 * (Nat.choose q 2 : ℤ)) +
       16500 * (q : ℤ) ^ 4) ≤ (Nat.choose n 4 : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hmain
    push_cast at h
    exact h
  have hq1Z : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hq2Z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
  have hq3Z : ((q - 3 : ℕ) : ℤ) = (q : ℤ) - 3 := by omega
  have hc2Z : 2 * (Nat.choose q 2 : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
    have h := congrArg (Nat.cast (R := ℤ)) (two_mul_choose_two q)
    push_cast at h; rwa [hq1Z] at h
  have hc3Z : 6 * (Nat.choose q 3 : ℤ) = (q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) := by
    have h := congrArg (Nat.cast (R := ℤ)) (six_mul_choose_three q)
    push_cast at h; rwa [hq1Z, hq2Z] at h
  have hc4Z : 24 * (Nat.choose q 4 : ℤ) =
      (q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) * ((q : ℤ) - 3) := by
    have h := congrArg (Nat.cast (R := ℤ)) (twentyFour_mul_choose_four q)
    push_cast at h; rwa [hq1Z, hq2Z, hq3Z] at h
  let S24 : ℤ :=
    24 * (816 * (Nat.choose q 4 : ℤ) +
       720 * ((q : ℤ) * (Nat.choose q 3 : ℤ)) +
       360 * (Nat.choose q 2 : ℤ) ^ 2 +
       10800 * ((q : ℤ) ^ 2 * (Nat.choose q 2 : ℤ)) +
       16500 * (q : ℤ) ^ 4)
  have hS24_poly : S24 =
      531456 * (q : ℤ) ^ 4 - 147456 * (q : ℤ) ^ 3 + 16896 * (q : ℤ) ^ 2 - 4896 * (q : ℤ) := by
    dsimp only [S24]
    have t1 : 24 * (816 * (Nat.choose q 4 : ℤ)) =
        816 * ((q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) * ((q : ℤ) - 3)) := by
      calc 24 * (816 * (Nat.choose q 4 : ℤ))
          = 816 * (24 * (Nat.choose q 4 : ℤ)) := by ring
        _ = 816 * ((q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) * ((q : ℤ) - 3)) := by rw [hc4Z]
    have t2 : 24 * (720 * ((q : ℤ) * (Nat.choose q 3 : ℤ))) =
        2880 * (q : ℤ) * ((q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2)) := by
      calc 24 * (720 * ((q : ℤ) * (Nat.choose q 3 : ℤ)))
          = 2880 * (q : ℤ) * (6 * (Nat.choose q 3 : ℤ)) := by ring
        _ = 2880 * (q : ℤ) * ((q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2)) := by rw [hc3Z]
    have t3 : 24 * (360 * (Nat.choose q 2 : ℤ) ^ 2) =
        2160 * ((q : ℤ) * ((q : ℤ) - 1)) ^ 2 := by
      calc 24 * (360 * (Nat.choose q 2 : ℤ) ^ 2)
          = 2160 * (2 * (Nat.choose q 2 : ℤ)) ^ 2 := by ring
        _ = 2160 * ((q : ℤ) * ((q : ℤ) - 1)) ^ 2 := by rw [hc2Z]
    have t4 : 24 * (10800 * ((q : ℤ) ^ 2 * (Nat.choose q 2 : ℤ))) =
        129600 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 1)) := by
      calc 24 * (10800 * ((q : ℤ) ^ 2 * (Nat.choose q 2 : ℤ)))
          = 129600 * (q : ℤ) ^ 2 * (2 * (Nat.choose q 2 : ℤ)) := by ring
        _ = 129600 * (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 1)) := by rw [hc2Z]
    rw [mul_add, mul_add, mul_add, mul_add, t1, t2, t3, t4]
    ring
  have hS24_ge : 1024 * (519 * (q : ℤ) ^ 4 - 144 * (q : ℤ) ^ 3) ≤ S24 := by
    rw [hS24_poly]
    have hdiff :
        531456 * (q : ℤ) ^ 4 - 147456 * (q : ℤ) ^ 3 + 16896 * (q : ℤ) ^ 2 - 4896 * (q : ℤ) -
          1024 * (519 * (q : ℤ) ^ 4 - 144 * (q : ℤ) ^ 3) =
        (q : ℤ) * (16896 * (q : ℤ) - 4896) := by ring
    have hpos : (0 : ℤ) ≤ (q : ℤ) * (16896 * (q : ℤ) - 4896) :=
      mul_nonneg (by omega) (by omega)
    exact sub_nonneg.mp (by rw [hdiff]; exact hpos)
  let r : ℕ := n % 32
  have hnr : n = 32 * q + r := (Nat.div_add_mod n 32).symm
  have hr_le : (r : ℤ) ≤ 31 := by
    have : r < 32 := Nat.mod_lt n (by omega)
    omega
  have hr_nonneg : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
  have h32q_pow4 : (n : ℤ) ^ 4 - 124 * (n : ℤ) ^ 3 ≤ (32 * (q : ℤ)) ^ 4 := by
    have hnZ : (n : ℤ) = 32 * (q : ℤ) + (r : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) hnr
      push_cast at h
      exact h
    have hid : (32 * (q : ℤ)) ^ 4 + 4 * (r : ℤ) * (n : ℤ) ^ 3 - (n : ℤ) ^ 4 =
        (r : ℤ) ^ 2 * (6 * (32 * (q : ℤ)) ^ 2 + 8 * (32 * (q : ℤ)) * (r : ℤ) + 3 * (r : ℤ) ^ 2) := by
      rw [hnZ]; ring
    have hnn : (0 : ℤ) ≤
        (r : ℤ) ^ 2 * (6 * (32 * (q : ℤ)) ^ 2 + 8 * (32 * (q : ℤ)) * (r : ℤ) + 3 * (r : ℤ) ^ 2) :=
      by positivity
    have h4r : 4 * (r : ℤ) * (n : ℤ) ^ 3 ≤ 124 * (n : ℤ) ^ 3 :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hsub1 : (0 : ℤ) ≤ (32 * (q : ℤ)) ^ 4 + 4 * (r : ℤ) * (n : ℤ) ^ 3 - (n : ℤ) ^ 4 := by
      rw [hid]; exact hnn
    linarith
  have h32q_pow3 : (32 * (q : ℤ)) ^ 3 ≤ (n : ℤ) ^ 3 := by
    have hle : 32 * (q : ℤ) ≤ (n : ℤ) := by
      have h := (Nat.cast_le (α := ℤ)).mpr (Nat.mul_div_le n 32)
      push_cast at h
      exact h
    exact pow_le_pow_left₀ (by positivity) hle 3
  have h1024_S24 : 519 * (n : ℤ) ^ 4 - 68964 * (n : ℤ) ^ 3 ≤ 1024 * S24 := by
    have h1 := mul_le_mul_of_nonneg_left h32q_pow4 (by norm_num : (0 : ℤ) ≤ 519)
    have h2 := mul_le_mul_of_nonneg_left h32q_pow3 (by norm_num : (0 : ℤ) ≤ 4608)
    have h3 := mul_le_mul_of_nonneg_left hS24_ge (by norm_num : (0 : ℤ) ≤ 1024)
    calc 519 * (n : ℤ) ^ 4 - 68964 * (n : ℤ) ^ 3
        = 519 * ((n : ℤ) ^ 4 - 124 * (n : ℤ) ^ 3) - 4608 * (n : ℤ) ^ 3 := by ring
      _ ≤ 519 * (32 * (q : ℤ)) ^ 4 - 4608 * (32 * (q : ℤ)) ^ 3 := sub_le_sub h1 h2
      _ = 1024 * (1024 * (519 * (q : ℤ) ^ 4 - 144 * (q : ℤ) ^ 3)) := by ring
      _ ≤ 1024 * S24 := h3
  have hc4_n_le : 24 * (Nat.choose n 4 : ℤ) ≤ (n : ℤ) ^ 4 := by
    have hNat : 24 * Nat.choose n 4 ≤ n ^ 4 := by
      rw [twentyFour_mul_choose_four]
      calc n * (n - 1) * (n - 2) * (n - 3)
          ≤ (n * n) * (n - 2) * (n - 3) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n (Nat.sub_le n 1)))
        _ ≤ (n * n * n) * (n - 3) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le n 2))
        _ ≤ n * n * n * n := Nat.mul_le_mul_left _ (Nat.sub_le n 3)
        _ = n ^ 4 := by ring
    have h := (Nat.cast_le (α := ℤ)).mpr hNat
    push_cast at h
    exact h
  have hZ : 24576 * (dominationNumber (tokenGraph (starGraph n) 5) : ℤ) ≤
      505 * (24 * (Nat.choose n 4 : ℤ)) + 68964 * (n : ℤ) ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left hmainZ (by norm_num : (0 : ℤ) ≤ 24576)
    have hc := mul_le_mul_of_nonneg_left hc4_n_le (by norm_num : (0 : ℤ) ≤ 519)
    refine le_of_add_le_add_right (a := 1024 * S24) ?_
    calc 24576 * (dominationNumber (tokenGraph (starGraph n) 5) : ℤ) + 1024 * S24
        = 24576 * ((dominationNumber (tokenGraph (starGraph n) 5) : ℤ) +
            (816 * (Nat.choose q 4 : ℤ) +
             720 * ((q : ℤ) * (Nat.choose q 3 : ℤ)) +
             360 * (Nat.choose q 2 : ℤ) ^ 2 +
             10800 * ((q : ℤ) ^ 2 * (Nat.choose q 2 : ℤ)) +
             16500 * (q : ℤ) ^ 4)) := by dsimp only [S24]; ring
      _ ≤ 24576 * (Nat.choose n 4 : ℤ) := hm
      _ = 505 * (24 * (Nat.choose n 4 : ℤ)) + 519 * (24 * (Nat.choose n 4 : ℤ)) := by ring
      _ ≤ 505 * (24 * (Nat.choose n 4 : ℤ)) + 519 * (n : ℤ) ^ 4 := add_le_add le_rfl hc
      _ = (505 * (24 * (Nat.choose n 4 : ℤ)) + 68964 * (n : ℤ) ^ 3) +
            (519 * (n : ℤ) ^ 4 - 68964 * (n : ℤ) ^ 3) := by ring
      _ ≤ (505 * (24 * (Nat.choose n 4 : ℤ)) + 68964 * (n : ℤ) ^ 3) + 1024 * S24 :=
            add_le_add le_rfl h1024_S24
  apply (Nat.cast_le (α := ℤ)).mp
  push_cast
  exact hZ

private lemma choose_four_lower_bound {n : ℕ} (hn : 12 ≤ n) :
    n ^ 4 - 6 * n ^ 3 ≤ 24 * Nat.choose n 4 ∧ n ^ 4 ≤ 48 * Nat.choose n 4 := by
  have hZ := congrArg (Nat.cast (R := ℤ)) (twentyFour_mul_choose_four n)
  push_cast at hZ
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have hn3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  rw [hn1, hn2, hn3] at hZ
  have h1Z : (n : ℤ) ^ 4 - 6 * (n : ℤ) ^ 3 ≤ 24 * (Nat.choose n 4 : ℤ) := by
    have hexp : 24 * (Nat.choose n 4 : ℤ) - ((n : ℤ) ^ 4 - 6 * (n : ℤ) ^ 3) =
        (n : ℤ) * (11 * (n : ℤ) - 6) := by
      rw [hZ]; ring
    have hnn : (0 : ℤ) ≤ (n : ℤ) * (11 * (n : ℤ) - 6) :=
      mul_nonneg (by omega) (by omega)
    exact sub_nonneg.mp (by rw [hexp]; exact hnn)
  have h2Z : (n : ℤ) ^ 4 ≤ 48 * (Nat.choose n 4 : ℤ) := by
    have hexp : 48 * (Nat.choose n 4 : ℤ) - (n : ℤ) ^ 4 =
        (n : ℤ) * ((n : ℤ) ^ 2 * ((n : ℤ) - 12) + (22 * (n : ℤ) - 12)) := by
      have h48 : 48 * (Nat.choose n 4 : ℤ) = 2 * (24 * (Nat.choose n 4 : ℤ)) := by ring
      rw [h48, hZ]; ring
    have hnn1 : (0 : ℤ) ≤ (n : ℤ) ^ 2 * ((n : ℤ) - 12) :=
      mul_nonneg (by positivity) (by omega)
    have hnn2 : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) ^ 2 * ((n : ℤ) - 12) + (22 * (n : ℤ) - 12)) :=
      mul_nonneg (by omega) (by omega)
    exact sub_nonneg.mp (by rw [hexp]; exact hnn2)
  have hsub : ((n ^ 4 - 6 * n ^ 3 : ℕ) : ℤ) = (n : ℤ) ^ 4 - 6 * (n : ℤ) ^ 3 := by
    have h6_12 : 6 * n ^ 3 ≤ 12 * n ^ 3 := by omega
    have h12_n : 12 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) hn
    have hle : 6 * n ^ 3 ≤ n ^ 4 := by simpa [pow_succ'] using le_trans h6_12 h12_n
    rw [Nat.cast_sub hle]; push_cast; rfl
  refine ⟨?_, ?_⟩
  · apply (Nat.cast_le (α := ℤ)).mp
    rw [hsub]
    push_cast
    exact h1Z
  · apply (Nat.cast_le (α := ℤ)).mp
    push_cast
    exact h2Z

/-- **Asymptotic domination density bound `505 / 1024 = 0.4931640625`**:
for every `ε > 0`, `γ(F_5(S_n)) ≤ (505 / 1024 + ε) C(n, 4)` for all sufficiently large `n`.
This strictly beats both `1 / 2 = 0.5` and the decoupled Giraud–Sidorenko Turán + modulo-`n`
zero-sum cover baseline `5 / 16 + 1 / 5 = 41 / 80 = 0.5125`. -/
theorem eventually_dominationNumber_tokenGraph_star_5_le_aux (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (dominationNumber (tokenGraph (starGraph n) 5) : ℝ) ≤
        ((505 : ℝ) / 1024 + ε) * (Nat.choose n 4 : ℝ) := by
  rcases exists_nat_gt ((2 * 68964 : ℝ) / (1024 * ε)) with ⟨M, hM⟩
  refine ⟨max 96 M, fun n hn => ?_⟩
  have hn96 : 96 ≤ n := le_trans (le_max_left 96 M) hn
  have hnM : M ≤ n := le_trans (le_max_right 96 M) hn
  have hkey := key_domination_5_scaled_bound hn96
  have hkeyR : (24576 : ℝ) * (dominationNumber (tokenGraph (starGraph n) 5) : ℝ) ≤
      505 * (24 * (Nat.choose n 4 : ℝ)) + 68964 * (n : ℝ) ^ 3 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hkey
    push_cast at h
    exact h
  have hchoose := (choose_four_lower_bound (by omega : 12 ≤ n)).2
  have hchooseR : (n : ℝ) ^ 4 ≤ 48 * (Nat.choose n 4 : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hchoose
    push_cast at h
    exact h
  have hn_gt : (2 * 68964 : ℝ) / (1024 * ε) < (n : ℝ) :=
    lt_of_lt_of_le hM (Nat.cast_le.mpr hnM)
  have hmul_gt : (2 * 68964 : ℝ) < (n : ℝ) * (1024 * ε) :=
    (div_lt_iff₀ (by positivity)).mp hn_gt
  have herr : 68964 * (n : ℝ) ^ 3 ≤ (1024 * ε) * (24 * (Nat.choose n 4 : ℝ)) := by
    have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    have hstep1 : 2 * 68964 * (n : ℝ) ^ 3 ≤ (1024 * ε) * (n : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hmul_gt) hn3_nn
      linarith [show (n : ℝ) * (1024 * ε) * (n : ℝ) ^ 3 = (1024 * ε) * (n : ℝ) ^ 4 by ring]
    have hstep2 : (1024 * ε) * (n : ℝ) ^ 4 ≤ (1024 * ε) * (48 * (Nat.choose n 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hchooseR (by positivity)
    linarith
  linarith

/-- **Effective strict sub-half domination bound**: for every `n ≥ 9859`,
`2 * γ(F_5(S_n)) < C(n, 4)`. -/
theorem two_mul_dominationNumber_tokenGraph_star_5_lt_of_ge_aux {n : ℕ} (hn : 9859 ≤ n) :
    2 * dominationNumber (tokenGraph (starGraph n) 5) < Nat.choose n 4 := by
  have hkey := key_domination_5_scaled_bound (by omega : 96 ≤ n)
  have hlow := (choose_four_lower_bound (by omega : 12 ≤ n)).1
  have hn3_pos : 0 < n ^ 3 := Nat.pow_pos (by omega)
  have h14 : 138012 * n ^ 3 < 14 * n ^ 4 := by
    have hmul : 138012 < 14 * n := by omega
    calc 138012 * n ^ 3 < (14 * n) * n ^ 3 := Nat.mul_lt_mul_of_pos_right hmul hn3_pos
      _ = 14 * n ^ 4 := by ring
  have h6n3 : 6 * n ^ 3 ≤ n ^ 4 := by
    have : 6 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) (by omega)
    simpa [pow_succ'] using this
  have hgap : 137928 * n ^ 3 < 14 * (24 * Nat.choose n 4) := by
    have h1 := Nat.mul_le_mul_left 14 hlow
    have h84 : 84 * n ^ 3 ≤ 14 * n ^ 4 := by
      calc 84 * n ^ 3 = 14 * (6 * n ^ 3) := by ring
        _ ≤ 14 * n ^ 4 := Nat.mul_le_mul_left 14 h6n3
    have hsub_add : 14 * (n ^ 4 - 6 * n ^ 3) + 84 * n ^ 3 = 14 * n ^ 4 := by
      rw [Nat.mul_sub_left_distrib, show 14 * (6 * n ^ 3) = 84 * n ^ 3 by ring]
      exact Nat.sub_add_cancel h84
    have h2 : 137928 * n ^ 3 + 84 * n ^ 3 < 14 * (24 * Nat.choose n 4) + 84 * n ^ 3 := by
      calc 137928 * n ^ 3 + 84 * n ^ 3
          = 138012 * n ^ 3 := by ring
        _ < 14 * n ^ 4 := h14
        _ = 14 * (n ^ 4 - 6 * n ^ 3) + 84 * n ^ 3 := hsub_add.symm
        _ ≤ 14 * (24 * Nat.choose n 4) + 84 * n ^ 3 := Nat.add_le_add h1 (le_refl _)
    exact Nat.lt_of_add_lt_add_right h2
  apply Nat.lt_of_mul_lt_mul_left (a := 24576)
  calc 24576 * (2 * dominationNumber (tokenGraph (starGraph n) 5))
      = 2 * (24576 * dominationNumber (tokenGraph (starGraph n) 5)) := by ring
    _ ≤ 2 * (505 * (24 * Nat.choose n 4) + 68964 * n ^ 3) := Nat.mul_le_mul_left 2 hkey
    _ = 1010 * (24 * Nat.choose n 4) + 137928 * n ^ 3 := by ring
    _ < 1010 * (24 * Nat.choose n 4) + 14 * (24 * Nat.choose n 4) :=
          Nat.add_lt_add_of_le_of_lt (le_refl _) hgap
    _ = 24576 * Nat.choose n 4 := by ring

/-- **Asymptotic strict sub-half domination theorem**: `2 * γ(F_5(S_n)) < C(n, 4)` for all
sufficiently large `n`. -/
theorem eventually_two_mul_dominationNumber_tokenGraph_star_5_lt_aux :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 * dominationNumber (tokenGraph (starGraph n) 5) < Nat.choose n 4 :=
  ⟨9859, fun _ hn => two_mul_dominationNumber_tokenGraph_star_5_lt_of_ge_aux hn⟩

/-- **Standalone pure-Mathlib `Finset` sub-half existence theorem**: for every `n ≥ 9859`,
there exists a `5`-uniform family `𝒟` of subsets of `Option (Fin n)` with `2 * 𝒟.card < C(n, 4)`
dominating every `5`-subset of `Option (Fin n)` under single-edge swaps across the star center
`none`. -/
theorem eventually_exists_star_5_token_dominating_finset_lt_half_aux :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ 𝒟 : Finset (Finset (Option (Fin n))),
        (∀ S ∈ 𝒟, S.card = 5) ∧
        (∀ T : Finset (Option (Fin n)), T.card = 5 →
          T ∈ 𝒟 ∨ ∃ S ∈ 𝒟, (symmDiff T S).card = 2 ∧ (none : Option (Fin n)) ∈ symmDiff T S) ∧
        2 * 𝒟.card < Nat.choose n 4 := by
  refine ⟨9859, fun n hn => ?_⟩
  rcases exists_star_token_dominating_finset_le
    (le_refl (dominationNumber (tokenGraph (starGraph n) 5))) with ⟨𝒟, h5, hdom, hle⟩
  have hlt := two_mul_dominationNumber_tokenGraph_star_5_lt_of_ge_aux hn
  exact ⟨𝒟, h5, hdom, lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) hlt⟩

end OrbitDominationAndAsymptotics

end TruthMines.Results.StarTokenGraphDomination
