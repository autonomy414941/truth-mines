import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chvátal Toughness Foundations, Tutte's 2-Factor Barrier, and `(2 - ε)`-Tough No-2-Factor Graphs

Chvátal (1973) defined a graph `G` to be `t`-tough if removing any vertex subset `S` that leaves
`c ≥ 2` connected components satisfies `|S| ≥ t * c`, observed that every Hamiltonian graph is
`1`-tough, and conjectured that there exists a finite threshold `t₀` such that every `t₀`-tough
graph on at least three vertices is Hamiltonian (`wp-chvatal-s-toughness-conjecture`).

This module establishes:
1. **Partition-Based Toughness Foundations**: `ComponentPartition G S parts` models any separation
   of `V \ S` into `parts.card ≥ 2` nonempty, pairwise-disjoint vertex sets with no `G`-edges
   between distinct parts. We prove spanning-supergraph monotonicity (`G ≤ H → IsTough t G →
   IsTough t H`), the connectivity lower bound `2 * t ≤ |S|`, and **Chvátal's 1973 Necessity
   Theorem**: every graph admitting a Hamiltonian cycle on `n ≥ 3` vertices is `1`-tough and admits
   a `2`-factor.
2. **Tutte's `2`-Factor Barrier Necessity Theorem**: Whenever `G` admits a `2`-regular spanning
   subgraph `F ≤ G`, every disjoint pair `(S, T)` and every `ComponentPartition G (S ∪ T) comps`
   satisfies `q_odd(S, T) ≤ 2 |S| + ∑_{t ∈ T} (deg_{G - S}(t) - 2)`.
3. **Explicit Hub-Subdivided `(2 - ε)`-Tough No-`2`-Factor Family (`ejksHubGraph s`)**: For every
   `s : ℕ` (`q = 2 s + 2`), `ejksHubGraph s` has *no `2`-factor* (hence is non-Hamiltonian), while
   its exact toughness equals `(4 s² + 7 s + 2) / (2 s² + 5 s + 3) = 2 - (3 s + 4) / (2 s² + 5 s + 3) → 2⁻`
   as `s → +∞`, formalizing the Enomoto–Jackson–Katerinis–Saito `2`-factor toughness barrier.
-/

namespace TruthMines.ChvatalToughnessRelaxations

section ToughnessFoundations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A separation of `V \ S` into nonempty, pairwise-disjoint vertex subsets `parts` with no edges
of `G` crossing between distinct members of `parts`. -/
structure ComponentPartition (G : SimpleGraph V) (S : Finset V)
    (parts : Finset (Finset V)) : Prop where
  nonempty_of_mem : ∀ P ∈ parts, P.Nonempty
  pairwise_disjoint : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q
  cover_compl : parts.biUnion id = Finset.univ \ S
  no_cross_edges : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → ∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v

/-- A finite simple graph `G` is `t`-tough (`IsTough t G`) if every vertex cutset `S` admitting a
separation of `V \ S` into `k ≥ 2` edge-disconnected nonempty parts satisfies `t * k ≤ |S|`. -/
def IsTough (t : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (parts : Finset (Finset V)),
    ComponentPartition G S parts → 2 ≤ parts.card → t * (parts.card : ℝ) ≤ (S.card : ℝ)

/-- Every vertex `v ∉ S` belongs to a member of `parts` in any `ComponentPartition G S parts`. -/
theorem ComponentPartition.exists_part_of_not_mem {G : SimpleGraph V} {S : Finset V}
    {parts : Finset (Finset V)} (hp : ComponentPartition G S parts) {v : V} (hv : v ∉ S) :
    ∃ P ∈ parts, v ∈ P := by
  have hmem : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
  rw [← hp.cover_compl, Finset.mem_biUnion] at hmem
  rcases hmem with ⟨P, hP, hvP⟩
  exact ⟨P, hP, hvP⟩

/-- Every vertex `v` in any member `P ∈ parts` lies outside `S`. -/
theorem ComponentPartition.not_mem_cut_of_mem_part {G : SimpleGraph V} {S : Finset V}
    {parts : Finset (Finset V)} (hp : ComponentPartition G S parts)
    {P : Finset V} (hP : P ∈ parts) {v : V} (hv : v ∈ P) : v ∉ S := by
  have hmem : v ∈ parts.biUnion id := Finset.mem_biUnion.mpr ⟨P, hP, hv⟩
  rw [hp.cover_compl] at hmem
  exact (Finset.mem_sdiff.mp hmem).2

/-- Uniqueness of the part containing a given vertex in a `ComponentPartition`. -/
theorem ComponentPartition.part_unique {G : SimpleGraph V} {S : Finset V}
    {parts : Finset (Finset V)} (hp : ComponentPartition G S parts)
    {P Q : Finset V} (hP : P ∈ parts) (hQ : Q ∈ parts) {v : V} (hvP : v ∈ P) (hvQ : v ∈ Q) :
    P = Q := by
  by_contra hne
  exact Finset.disjoint_left.mp (hp.pairwise_disjoint P hP Q hQ hne) hvP hvQ

/-- Spanning-supergraph monotonicity of toughness: adding edges cannot decrease toughness. -/
theorem IsTough.mono {t : ℝ} {G H : SimpleGraph V} (hGH : G ≤ H) (ht : IsTough t G) :
    IsTough t H := by
  intro S parts hp h2
  refine ht S parts ⟨hp.nonempty_of_mem, hp.pairwise_disjoint, hp.cover_compl, ?_⟩ h2
  intro P hP Q hQ hne u hu v hv hadjG
  exact hp.no_cross_edges P hP Q hQ hne u hu v hv (hGH hadjG)

/-- Toughness monotonicity in the threshold parameter `t₁ ≤ t₂`. -/
theorem IsTough.of_le {t₁ t₂ : ℝ} {G : SimpleGraph V} (hle : t₁ ≤ t₂) (ht : IsTough t₂ G) :
    IsTough t₁ G := by
  intro S parts hp h2
  have hk : (0 : ℝ) ≤ (parts.card : ℝ) := Nat.cast_nonneg _
  exact le_trans (mul_le_mul_of_nonneg_right hle hk) (ht S parts hp h2)

/-- Vertex-connectivity lower bound: every disconnecting cutset `S` of a `t`-tough graph (`t ≥ 0`)
has cardinality at least `2 * t`. -/
theorem two_mul_le_separator_card_of_isTough {t : ℝ} {G : SimpleGraph V}
    (ht : 0 ≤ t) (hG : IsTough t G) {S : Finset V} {parts : Finset (Finset V)}
    (hp : ComponentPartition G S parts) (h2 : 2 ≤ parts.card) :
    2 * t ≤ (S.card : ℝ) := by
  have h2R : (2 : ℝ) ≤ (parts.card : ℝ) := Nat.ofNat_le_cast.mpr h2
  calc
    2 * t = t * 2 := mul_comm _ _
    _ ≤ t * (parts.card : ℝ) := mul_le_mul_of_nonneg_left h2R ht
    _ ≤ (S.card : ℝ) := hG S parts hp h2

/-- Next index `(i + 1) mod n` along `Fin n` for `n > 0`. -/
def finSuccMod {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

/-- Previous index `(i + n - 1) mod n` along `Fin n` for `n > 0`, inverse to `finSuccMod`. -/
def finPredMod {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩

/-- Explicit Hamiltonian cycle witness on `G : SimpleGraph V` parameterized by a cyclic ordering
`cyc : Fin n ≃ V` with `3 ≤ n`. -/
structure HamiltonianCycleWitness (G : SimpleGraph V) (n : ℕ) where
  three_le : 3 ≤ n
  cyc : Fin n ≃ V
  adj_succ : ∀ i : Fin n,
    G.Adj (cyc i) (cyc (finSuccMod (lt_of_lt_of_le (by decide : 0 < 3) three_le) i))

/-- `finPredMod` is a left inverse to `finSuccMod`. -/
theorem finPredMod_finSuccMod {n : ℕ} (hn : 1 < n) (i : Fin n) :
    finPredMod (lt_trans zero_lt_one hn) (finSuccMod (lt_trans zero_lt_one hn) i) = i := by
  apply Fin.ext
  dsimp [finPredMod, finSuccMod]
  by_cases hlast : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlast]
    have h1 : i.1 + 1 + n - 1 = i.1 + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · have heq : i.1 + 1 = n := by omega
    rw [heq, Nat.mod_self]
    have h2 : 0 + n - 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt i.2]

/-- `finSuccMod` is a left inverse to `finPredMod`. -/
theorem finSuccMod_finPredMod {n : ℕ} (hn : 1 < n) (i : Fin n) :
    finSuccMod (lt_trans zero_lt_one hn) (finPredMod (lt_trans zero_lt_one hn) i) = i := by
  apply Fin.ext
  dsimp [finSuccMod, finPredMod]
  by_cases hi0 : i.1 = 0
  · rw [hi0]
    have hlt : 0 + n - 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : 0 + n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have hrew : i.1 + n - 1 = (i.1 - 1) + n := by omega
    have hlt : i.1 - 1 < n := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt i.2]

/-- `finSuccMod` is injective on `Fin n` for `1 < n`. -/
theorem finSuccMod_injective {n : ℕ} (hn : 1 < n) :
    Function.Injective (finSuccMod (lt_trans zero_lt_one hn)) := by
  intro i j h
  have h1 := congr_arg (finPredMod (lt_trans zero_lt_one hn)) h
  rwa [finPredMod_finSuccMod hn, finPredMod_finSuccMod hn] at h1

/-- Discrete cyclic exit lemma: for any predicate `p : Fin n → Prop` (`0 < n`) that holds at `i₀`
and fails at `j₀`, there exists `k : Fin n` with `p k` and `¬ p (finSuccMod hn k)`. -/
theorem exists_cyclic_boundary {n : ℕ} (hn : 0 < n) (p : Fin n → Prop) [DecidablePred p]
    {i₀ j₀ : Fin n} (hi : p i₀) (hj : ¬ p j₀) :
    ∃ k : Fin n, p k ∧ ¬ p (finSuccMod hn k) := by
  let step (m : ℕ) : Fin n := ⟨(i₀.1 + m) % n, Nat.mod_lt _ hn⟩
  have hreach : ∃ m : ℕ, m < n ∧ ¬ p (step m) := by
    refine ⟨(j₀.1 + n - i₀.1) % n, Nat.mod_lt _ hn, ?_⟩
    have hstep_j : step ((j₀.1 + n - i₀.1) % n) = j₀ := by
      apply Fin.ext
      dsimp [step]
      rw [Nat.add_mod_mod]
      have h1 : i₀.1 + (j₀.1 + n - i₀.1) = j₀.1 + n := by
        have hi_lt := i₀.2
        omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
    rwa [hstep_j]
  suffices ∀ m : ℕ, ¬ p (step m) → ∃ k : Fin n, p k ∧ ¬ p (finSuccMod hn k) by
    rcases hreach with ⟨m, _, hm⟩
    exact this m hm
  intro m
  induction m with
  | zero =>
    intro h0
    have hstep0 : step 0 = i₀ := by
      apply Fin.ext
      dsimp [step]
      simp [Nat.mod_eq_of_lt i₀.2]
    rw [hstep0] at h0
    exact absurd hi h0
  | succ r ih =>
    intro hsr
    by_cases hr : p (step r)
    · refine ⟨step r, hr, ?_⟩
      have hsucc : finSuccMod hn (step r) = step (r + 1) := by
        apply Fin.ext
        dsimp [finSuccMod, step]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rwa [hsucc]
    · exact ih hr

/-- **Chvátal's 1973 Necessity Theorem**: every finite simple graph admitting a Hamiltonian cycle on
`n ≥ 3` vertices is `1`-tough (`IsTough 1 G`). -/
theorem isTough_one_of_hamiltonianCycle {G : SimpleGraph V} {n : ℕ}
    (hc : HamiltonianCycleWitness G n) : IsTough 1 G := by
  have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hc.three_le
  have hn1 : 1 < n := lt_of_lt_of_le (by decide : 1 < 3) hc.three_le
  intro S parts hp h2
  rw [one_mul]
  have hnat : parts.card ≤ S.card := by
    have hexit : ∀ P ∈ parts, ∃ k : Fin n,
        hc.cyc k ∈ P ∧ hc.cyc (finSuccMod hn0 k) ∈ S := by
      intro P hP
      obtain ⟨u, huP⟩ := hp.nonempty_of_mem P hP
      have hcard_gt1 : 1 < parts.card := lt_of_lt_of_le one_lt_two h2
      obtain ⟨Q, hQ, hQP⟩ := Finset.exists_mem_ne hcard_gt1 P
      obtain ⟨v, hvQ⟩ := hp.nonempty_of_mem Q hQ
      have hv_not_P : v ∉ P :=
        Finset.disjoint_right.mp (hp.pairwise_disjoint P hP Q hQ hQP.symm) hvQ
      obtain ⟨k, hkP, hk_next_not_P⟩ := exists_cyclic_boundary hn0
        (fun i => hc.cyc i ∈ P)
        (i₀ := hc.cyc.symm u) (j₀ := hc.cyc.symm v)
        (by simpa using huP) (by simpa using hv_not_P)
      refine ⟨k, hkP, ?_⟩
      by_contra hnotS
      obtain ⟨R, hR, hnextR⟩ := hp.exists_part_of_not_mem hnotS
      have hPR : P ≠ R := by
        intro heq
        subst heq
        exact hk_next_not_P hnextR
      have hadj : G.Adj (hc.cyc k) (hc.cyc (finSuccMod hn0 k)) := hc.adj_succ k
      exact hp.no_cross_edges P hP R hR hPR _ hkP _ hnextR hadj
    choose boundaryIdx hboundary using hexit
    let exitVertex : {P : Finset V // P ∈ parts} → V :=
      fun P => hc.cyc (finSuccMod hn0 (boundaryIdx P.1 P.2))
    let toCut : {P : Finset V // P ∈ parts} → {s : V // s ∈ S} :=
      fun P => ⟨exitVertex P, (hboundary P.1 P.2).2⟩
    have hinj : Function.Injective toCut := by
      intro P₁ P₂ heq
      have hval : exitVertex P₁ = exitVertex P₂ := congr_arg Subtype.val heq
      have hcyc_eq := hc.cyc.injective hval
      have hk_eq := finSuccMod_injective hn1 hcyc_eq
      have hmem1 : hc.cyc (boundaryIdx P₁.1 P₁.2) ∈ P₁.1 := (hboundary P₁.1 P₁.2).1
      have hmem2 : hc.cyc (boundaryIdx P₁.1 P₁.2) ∈ P₂.1 := by
        rw [hk_eq]
        exact (hboundary P₂.1 P₂.2).1
      apply Subtype.ext
      exact hp.part_unique P₁.2 P₂.2 hmem1 hmem2
    have hcard_le := Fintype.card_le_of_injective toCut hinj
    simpa only [Fintype.card_coe] using hcard_le
  exact Nat.cast_le.mpr hnat

end ToughnessFoundations

section TutteTwoFactorBarrier

/-- A finite simple graph `G` admits a `2`-factor (`HasTwoFactor G`) if it contains a `2`-regular
spanning subgraph `F ≤ G`. -/
def HasTwoFactor {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj),
    F ≤ G ∧ ∀ v : V, (Finset.univ.filter (F.Adj v)).card = 2

/-- Every graph admitting a Hamiltonian cycle on `n ≥ 3` vertices admits a `2`-factor. -/
theorem hasTwoFactor_of_hamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (hc : HamiltonianCycleWitness G n) : HasTwoFactor G := by
  classical
  have hn3 : 3 ≤ n := hc.three_le
  have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hn3
  have hn1 : 1 < n := lt_of_lt_of_le (by decide : 1 < 3) hn3
  let cycRel (u v : V) : Prop :=
    hc.cyc.symm v = finSuccMod hn0 (hc.cyc.symm u) ∨
      hc.cyc.symm u = finSuccMod hn0 (hc.cyc.symm v)
  have hirr : ∀ u : V, ¬ cycRel u u := by
    intro u h
    have hself : hc.cyc.symm u = finSuccMod hn0 (hc.cyc.symm u) := by
      rcases h with h1 | h1 <;> exact h1
    set i := hc.cyc.symm u
    have hval : i.1 = (i.1 + 1) % n := congr_arg Fin.val hself
    by_cases hlt : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have heq : i.1 + 1 = n := by omega
      rw [heq, Nat.mod_self] at hval; omega
  let F : SimpleGraph V :=
    { Adj := cycRel
      symm := ⟨fun _ _ h => Or.symm h⟩
      loopless := ⟨hirr⟩ }
  refine ⟨F, inferInstance, ?_, ?_⟩
  · intro u v hadj
    rcases hadj with h1 | h1
    · have hu : u = hc.cyc (hc.cyc.symm u) := (hc.cyc.apply_symm_apply u).symm
      have hv : v = hc.cyc (finSuccMod hn0 (hc.cyc.symm u)) := by
        rw [← h1, hc.cyc.apply_symm_apply]
      have hedge := hc.adj_succ (hc.cyc.symm u)
      rwa [← hu, ← hv] at hedge
    · have hv : v = hc.cyc (hc.cyc.symm v) := (hc.cyc.apply_symm_apply v).symm
      have hu : u = hc.cyc (finSuccMod hn0 (hc.cyc.symm v)) := by
        rw [← h1, hc.cyc.apply_symm_apply]
      have hedge := (hc.adj_succ (hc.cyc.symm v)).symm
      rwa [← hu, ← hv] at hedge
  · intro v
    set i := hc.cyc.symm v
    let vNext := hc.cyc (finSuccMod hn0 i)
    let vPrev := hc.cyc (finPredMod hn0 i)
    have hne : vNext ≠ vPrev := by
      intro heq
      have hfin := hc.cyc.injective heq
      have h2steps : finSuccMod hn0 (finSuccMod hn0 i) = i := by
        have h1 := congr_arg (finSuccMod hn0) hfin
        rwa [finSuccMod_finPredMod hn1] at h1
      have hval : ((i.1 + 1) % n + 1) % n = i.1 := congr_arg Fin.val h2steps
      have hmod2 : (i.1 + 2) % n = i.1 := by
        simpa [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc] using hval
      by_cases hlt : i.1 + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
      · have hlt2 : i.1 + 2 - n < n := by have := i.2; omega
        have hrew : i.1 + 2 = (i.1 + 2 - n) + n := by omega
        have hsub : (i.1 + 2) % n = i.1 + 2 - n := by
          conv_lhs => rw [hrew]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hsub] at hmod2
        omega
    have hset : Finset.univ.filter (F.Adj v) = {vNext, vPrev} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      dsimp [F, cycRel, vNext, vPrev, i]
      constructor
      · rintro (h1 | h2)
        · left; rw [← hc.cyc.apply_symm_apply w, h1]
        · right
          have h3 := congr_arg (finPredMod hn0) h2
          rw [finPredMod_finSuccMod hn1] at h3
          rw [← hc.cyc.apply_symm_apply w, ← h3]
      · rintro (rfl | rfl)
        · left; simp
        · right; simp [finSuccMod_finPredMod hn1]
    rw [hset, Finset.card_pair hne]

/-- Count of directed adjacencies `(u, v) ∈ A ×ˢ B` in a graph `H`. -/
def dirEdges {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).card

/-- Symmetry `dirEdges H A B = dirEdges H B A`. -/
theorem dirEdges_comm {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) :
    dirEdges H A B = dirEdges H B A := by
  unfold dirEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, H.adj_symm h.2⟩
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rfl
  · intro ⟨b, a⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h
    exact ⟨(a, b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1.2, h.1.1⟩, H.adj_symm h.2⟩, rfl⟩

/-- Monotonicity `dirEdges F A B ≤ dirEdges G A B` when `F ≤ G`. -/
theorem dirEdges_mono {V : Type*} {F G : SimpleGraph V}
    [DecidableRel F.Adj] [DecidableRel G.Adj]
    (hFG : F ≤ G) (A B : Finset V) : dirEdges F A B ≤ dirEdges G A B := by
  unfold dirEdges
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hFG hp.2⟩

/-- Additivity of `dirEdges H A (B₁ ∪ B₂)` for disjoint `B₁, B₂`. -/
theorem dirEdges_union_right {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B₁ B₂ : Finset V) (hdisj : Disjoint B₁ B₂) :
    dirEdges H A (B₁ ∪ B₂) = dirEdges H A B₁ + dirEdges H A B₂ := by
  unfold dirEdges
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ h1 h2
  simp only [Finset.mem_product] at h1 h2
  exact Finset.disjoint_left.mp hdisj h1.2 h2.2

/-- Additivity of `dirEdges H (A₁ ∪ A₂) B` for disjoint `A₁, A₂`. -/
theorem dirEdges_union_left {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (A₁ A₂ B : Finset V) (hdisj : Disjoint A₁ A₂) :
    dirEdges H (A₁ ∪ A₂) B = dirEdges H A₁ B + dirEdges H A₂ B := by
  rw [dirEdges_comm, dirEdges_union_right H B A₁ A₂ hdisj, dirEdges_comm H B A₁,
    dirEdges_comm H B A₂]

/-- Row expansion `dirEdges H A B = ∑ u ∈ A, |(B.filter (H.Adj u))|`. -/
theorem dirEdges_eq_sum_deg {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) :
    dirEdges H A B = ∑ u ∈ A, (B.filter (H.Adj u)).card := by
  induction A using Finset.induction_on with
  | empty =>
    unfold dirEdges
    simp
  | @insert u A' hu ih =>
    have hd : Disjoint ({u} : Finset V) A' := Finset.disjoint_singleton_left.mpr hu
    have hins : insert u A' = ({u} : Finset V) ∪ A' := by ext x; simp
    rw [Finset.sum_insert hu, ← ih, hins, dirEdges_union_left H {u} A' B hd]
    congr 1
    unfold dirEdges
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
      rcases hp with ⟨⟨rfl, hb⟩, hadj⟩
      exact ⟨hb, hadj⟩
    · intro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp1 hp2
      dsimp at h
      rw [hp1.1.1, hp2.1.1, h]
    · intro b hb
      simp only [Finset.mem_filter] at hb
      exact ⟨(u, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, hb.1⟩, hb.2⟩, rfl⟩

/-- Even parity of internal directed edges `dirEdges F A A`. -/
theorem even_dirEdges_self {V : Type*} [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (A : Finset V) :
    Even (dirEdges F A A) := by
  induction A using Finset.induction_on with
  | empty =>
    unfold dirEdges
    simp
  | @insert a B ha ih =>
    have hdisj : Disjoint ({a} : Finset V) B := Finset.disjoint_singleton_left.mpr ha
    have h1 : insert a B = ({a} : Finset V) ∪ B := by ext x; simp
    rw [h1, dirEdges_union_left F {a} B _ hdisj, dirEdges_union_right F {a} {a} B hdisj,
      dirEdges_union_right F B {a} B hdisj]
    have hloop : dirEdges F {a} {a} = 0 := by
      unfold dirEdges
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨v1, v2⟩ hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
      exact F.loopless.irrefl a
    rw [hloop, zero_add, dirEdges_comm F B {a}]
    rcases ih with ⟨m, hm⟩
    rw [hm]
    refine ⟨dirEdges F {a} B + m, ?_⟩
    omega

/-- Additivity of `dirEdges H (parts.biUnion id) B` across pairwise-disjoint `parts`. -/
theorem dirEdges_biUnion_left {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (parts : Finset (Finset V))
    (hdisj : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q) (B : Finset V) :
    dirEdges H (parts.biUnion id) B = ∑ P ∈ parts, dirEdges H P B := by
  rw [dirEdges_eq_sum_deg, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun P _ => (dirEdges_eq_sum_deg H P B).symm
  · intro P hP Q hQ hne
    exact hdisj P hP Q hQ hne

/-- **Tutte's `2`-Factor Barrier Necessity Theorem**: if `G` admits a `2`-factor, then for any
disjoint subsets `S, T ⊆ V` and any `ComponentPartition G (S ∪ T) comps`, the number of parts
`C ∈ comps` with `Odd (dirEdges G C T)` is at most
`2 * |S| + ∑_{t ∈ T} (deg_{G - S}(t) - 2)`. -/
theorem tutte_two_factor_barrier_of_hasTwoFactor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2F : HasTwoFactor G) {S T : Finset V} (hST : Disjoint S T)
    {comps : Finset (Finset V)} (hcomp : ComponentPartition G (S ∪ T) comps) :
    ((comps.filter (fun C => Odd (dirEdges G C T))).card : ℤ) ≤
      2 * (S.card : ℤ) +
        ∑ t ∈ T, ((((Finset.univ \ S).filter (G.Adj t)).card : ℤ) - 2) := by
  rcases h2F with ⟨F, _, hFG, hFreg⟩
  set R := Finset.univ \ (S ∪ T)
  have hR_disj_ST : Disjoint R (S ∪ T) := Finset.sdiff_disjoint
  have hR_disj_S : Disjoint R S := Disjoint.mono_right Finset.subset_union_left hR_disj_ST
  have hR_disj_T : Disjoint R T := Disjoint.mono_right Finset.subset_union_right hR_disj_ST
  have hcomp_one : ∀ C ∈ comps, Odd (dirEdges G C T) →
      1 ≤ dirEdges F C S + (dirEdges G C T - dirEdges F C T) := by
    intro C hC hodd
    have hle_CT : dirEdges F C T ≤ dirEdges G C T := dirEdges_mono hFG C T
    by_cases hstrict : dirEdges F C T < dirEdges G C T
    · omega
    · have heq_CT : dirEdges F C T = dirEdges G C T := by omega
      have hC_univ : dirEdges F C Finset.univ =
          dirEdges F C C + dirEdges F C S + dirEdges F C T := by
        have hsub_zero : dirEdges F C (R \ C) = 0 := by
          unfold dirEdges
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨u, v⟩ hp
          rcases Finset.mem_product.mp hp with ⟨huC, hvRC⟩
          rcases Finset.mem_sdiff.mp hvRC with ⟨hvR, hv_notC⟩
          have hv_not_ST : v ∉ S ∪ T := (Finset.mem_sdiff.mp hvR).2
          intro hadjF
          obtain ⟨D, hD, hvD⟩ := hcomp.exists_part_of_not_mem hv_not_ST
          have hCD : C ≠ D := fun heq => hv_notC (heq ▸ hvD)
          exact hcomp.no_cross_edges C hC D hD hCD u huC v hvD (hFG hadjF)
        have hC_sub_R : C ⊆ R := by
          intro u hu
          have h1 : u ∈ comps.biUnion id := Finset.mem_biUnion.mpr ⟨C, hC, hu⟩
          rwa [hcomp.cover_compl] at h1
        have huniv_eq : (Finset.univ : Finset V) = ((C ∪ (R \ C)) ∪ S) ∪ T := by
          have hCR : C ∪ (R \ C) = R := Finset.union_sdiff_of_subset hC_sub_R
          rw [hCR]
          ext x
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, R, true_and, true_iff]
          by_cases hxS : x ∈ S
          · exact Or.inl (Or.inr hxS)
          · by_cases hxT : x ∈ T
            · exact Or.inr hxT
            · exact Or.inl (Or.inl fun h => h.elim hxS hxT)
        have hd_CRC : Disjoint C (R \ C) := Finset.disjoint_sdiff
        have hd_RS : Disjoint (C ∪ (R \ C)) S := by
          rw [Finset.union_sdiff_of_subset hC_sub_R]; exact hR_disj_S
        have hd_RST : Disjoint ((C ∪ (R \ C)) ∪ S) T := by
          rw [Finset.union_sdiff_of_subset hC_sub_R, Finset.disjoint_union_left]
          exact ⟨hR_disj_T, hST⟩
        rw [huniv_eq, dirEdges_union_right F C _ T hd_RST,
          dirEdges_union_right F C _ S hd_RS, dirEdges_union_right F C C (R \ C) hd_CRC,
          hsub_zero, add_zero]
      have hC_deg : dirEdges F C Finset.univ = 2 * C.card := by
        rw [dirEdges_eq_sum_deg]
        have hsum : ∑ u ∈ C, (Finset.univ.filter (F.Adj u)).card = ∑ _ ∈ C, 2 :=
          Finset.sum_congr rfl fun u _ => hFreg u
        rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
      rcases even_dirEdges_self F C with ⟨m1, hm1⟩
      rcases hodd with ⟨m2, hm2⟩
      rw [hC_deg, hm1, heq_CT, hm2] at hC_univ
      omega
  have hodd_le : (comps.filter (fun C => Odd (dirEdges G C T))).card ≤
      dirEdges F R S + dirEdges G R T - dirEdges F R T := by
    have hsum1 : (comps.filter (fun C => Odd (dirEdges G C T))).card ≤
        ∑ C ∈ comps, (dirEdges F C S + (dirEdges G C T - dirEdges F C T)) := by
      calc
        (comps.filter (fun C => Odd (dirEdges G C T))).card
            = ∑ _ ∈ comps.filter (fun C => Odd (dirEdges G C T)), 1 := by simp
        _ ≤ ∑ C ∈ comps.filter (fun C => Odd (dirEdges G C T)),
              (dirEdges F C S + (dirEdges G C T - dirEdges F C T)) :=
            Finset.sum_le_sum fun C hC =>
              hcomp_one C (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2
        _ ≤ ∑ C ∈ comps, (dirEdges F C S + (dirEdges G C T - dirEdges F C T)) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ comps)
    have hRS : ∑ C ∈ comps, dirEdges F C S = dirEdges F R S := by
      rw [← dirEdges_biUnion_left F comps hcomp.pairwise_disjoint S, hcomp.cover_compl]
    have hRT_F : ∑ C ∈ comps, dirEdges F C T = dirEdges F R T := by
      rw [← dirEdges_biUnion_left F comps hcomp.pairwise_disjoint T, hcomp.cover_compl]
    have hRT_G : ∑ C ∈ comps, dirEdges G C T = dirEdges G R T := by
      rw [← dirEdges_biUnion_left G comps hcomp.pairwise_disjoint T, hcomp.cover_compl]
    have hadd_F :
        ∑ C ∈ comps, (dirEdges G C T - dirEdges F C T) + ∑ C ∈ comps, dirEdges F C T =
          ∑ C ∈ comps, dirEdges G C T := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C _ => Nat.sub_add_cancel (dirEdges_mono hFG C T)
    rw [Finset.sum_add_distrib, hRS] at hsum1
    rw [hRT_F, hRT_G] at hadd_F
    have hle_RT : dirEdges F R T ≤ dirEdges G R T := dirEdges_mono hFG R T
    omega
  have hS_bound : dirEdges F R S + dirEdges F T S ≤ 2 * S.card := by
    have h1 : dirEdges F R S + dirEdges F T S = dirEdges F (R ∪ T) S :=
      (dirEdges_union_left F R T S hR_disj_T).symm
    have h2 : dirEdges F (R ∪ T) S ≤ dirEdges F Finset.univ S := by
      rw [dirEdges_comm F (R ∪ T) S, dirEdges_comm F Finset.univ S]
      unfold dirEdges
      refine Finset.card_le_card fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.1, Finset.mem_univ _⟩, hp.2⟩
    have h3 : dirEdges F Finset.univ S = 2 * S.card := by
      rw [dirEdges_comm, dirEdges_eq_sum_deg]
      have hs : ∑ u ∈ S, (Finset.univ.filter (F.Adj u)).card = ∑ _ ∈ S, 2 :=
        Finset.sum_congr rfl fun u _ => hFreg u
      rw [hs, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hT_F : 2 * T.card = dirEdges F T T + dirEdges F T S + dirEdges F R T := by
    have huniv : (Finset.univ : Finset V) = (T ∪ S) ∪ R := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, R, true_and, true_iff]
      by_cases hxT : x ∈ T
      · exact Or.inl (Or.inl hxT)
      · by_cases hxS : x ∈ S
        · exact Or.inl (Or.inr hxS)
        · exact Or.inr fun h => h.elim hxS hxT
    have hd1 : Disjoint T S := hST.symm
    have hd2 : Disjoint (T ∪ S) R := by
      rw [Finset.union_comm]; exact hR_disj_ST.symm
    have hdegT : dirEdges F T Finset.univ = 2 * T.card := by
      rw [dirEdges_eq_sum_deg]
      have hs : ∑ u ∈ T, (Finset.univ.filter (F.Adj u)).card = ∑ _ ∈ T, 2 :=
        Finset.sum_congr rfl fun u _ => hFreg u
      rw [hs, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hdegT, huniv, dirEdges_union_right F T (T ∪ S) R hd2,
      dirEdges_union_right F T T S hd1, dirEdges_comm F T R]
  have hT_G :
      (∑ t ∈ T, ((Finset.univ \ S).filter (G.Adj t)).card) =
        dirEdges G T T + dirEdges G R T := by
    rw [← dirEdges_eq_sum_deg G T (Finset.univ \ S)]
    have hsdiff : Finset.univ \ S = T ∪ R := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, R]
      constructor
      · intro hxS
        by_cases hxT : x ∈ T
        · exact Or.inl hxT
        · exact Or.inr fun h => h.elim hxS hxT
      · rintro (hxT | hnot)
        · exact Finset.disjoint_right.mp hST hxT
        · exact fun hxS => hnot (Or.inl hxS)
    rw [hsdiff, dirEdges_union_right G T T R hR_disj_T.symm, dirEdges_comm G T R]
  have hmono_TT : dirEdges F T T ≤ dirEdges G T T := dirEdges_mono hFG T T
  have hmono_RT : dirEdges F R T ≤ dirEdges G R T :=
    dirEdges_mono hFG R T
  have hsum_Z :
      (∑ t ∈ T, ((((Finset.univ \ S).filter (G.Adj t)).card : ℤ) - 2)) =
        ((∑ t ∈ T, ((Finset.univ \ S).filter (G.Adj t)).card : ℕ) : ℤ) - 2 * (T.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  rw [hsum_Z, hT_G]
  omega

end TutteTwoFactorBarrier

section EjksHubFamily

/-- Strictly ordered pairs `(j, k)` with `j < k` in `Fin q`, indexing the `q(q - 1) / 2`
3-vertex bridge gadgets. -/
abbrev PairIdx (q : ℕ) := {p : Fin q × Fin q // p.1 < p.2}

/-- Exact cardinality identity `2 * |PairIdx q| = q * (q - 1)`. -/
theorem two_mul_card_pairIdx (q : ℕ) :
    2 * Fintype.card (PairIdx q) = q * (q - 1) := by
  let diag : Finset (Fin q × Fin q) := Finset.univ.filter (fun p => p.1 = p.2)
  let upper : Finset (Fin q × Fin q) := Finset.univ.filter (fun p => p.1 < p.2)
  let lower : Finset (Fin q × Fin q) := Finset.univ.filter (fun p => p.2 < p.1)
  have hcover : (Finset.univ : Finset (Fin q × Fin q)) = (diag ∪ upper) ∪ lower := by
    ext ⟨a, b⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
      diag, upper, lower]
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inl (Or.inl heq)
    · exact Or.inr hgt
  have hd1 : Disjoint diag upper := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_filter, diag, upper] at h1 h2
    exact ne_of_lt h2.2 h1.2
  have hd2 : Disjoint (diag ∪ upper) lower := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, diag, upper, lower] at h1 h2
    rcases h1 with h1 | h1
    · exact ne_of_lt h2.2 h1.2.symm
    · exact lt_asymm h1.2 h2.2
  have hcard_univ : (Finset.univ : Finset (Fin q × Fin q)).card = q * q := by
    simp
  have hcard_diag : diag.card = q := by
    have heq : diag = (Finset.univ : Finset (Fin q)).image (fun a => (a, a)) := by
      ext ⟨a, b⟩
      simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; subst h; exact ⟨a, rfl⟩
      · rintro ⟨c, hc⟩; rcases Prod.mk.inj hc with ⟨rfl, rfl⟩; rfl
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hcard_swap : lower.card = upper.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lower, upper] at h ⊢
      exact h
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, upper] at h
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have hcard_upper : Fintype.card (PairIdx q) = upper.card := by
    rw [Fintype.card_subtype]
  rw [hcover, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    hcard_diag, hcard_swap, ← hcard_upper] at hcard_univ
  cases q with
  | zero =>
    change 0 + (Fintype.card (PairIdx 0) + Fintype.card (PairIdx 0)) = 0 at hcard_univ
    omega
  | succ m =>
    have hmul : (m + 1) * (m + 1) = (m + 1) + (m + 1) * m := by ring
    change (m + 1) + Fintype.card (PairIdx (m + 1)) + Fintype.card (PairIdx (m + 1)) =
      (m + 1) * (m + 1) at hcard_univ
    simp only [Nat.add_sub_cancel]
    omega

/-- Three positions in each bridge gadget `(j < k)`: `leftPort` (in clique `j`), `midSubdiv`
(degree-2 subdivision vertex in `T`), and `rightPort` (in clique `k`). -/
inductive BridgePos
  | leftPort
  | midSubdiv
  | rightPort
  deriving DecidableEq

/-- Equivalence `BridgePos ≃ Fin 3` providing `Fintype BridgePos` with `card = 3`. -/
def bridgePosEquivFin3 : BridgePos ≃ Fin 3 where
  toFun
    | .leftPort => 0
    | .midSubdiv => 1
    | .rightPort => 2
  invFun
    | ⟨0, _⟩ => .leftPort
    | ⟨1, _⟩ => .midSubdiv
    | ⟨2, _⟩ => .rightPort
  left_inv p := by cases p <;> rfl
  right_inv i := by match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

instance instFintypeBridgePos : Fintype BridgePos :=
  Fintype.ofEquiv (Fin 3) bridgePosEquivFin3.symm

/-- Vertex type of `ejksHubGraph s` (`q = 2 s + 2`). -/
inductive EjksVertex (s : ℕ)
  | apex (i : Fin s)
  | hub (j : Fin (2 * s + 2))
  | bridge (e : PairIdx (2 * s + 2)) (pos : BridgePos)
  deriving DecidableEq

/-- Equivalence equipping `EjksVertex s` with `Fintype`. -/
def ejksVertexEquiv (s : ℕ) :
    EjksVertex s ≃ (Fin s ⊕ Fin (2 * s + 2) ⊕ (PairIdx (2 * s + 2) × BridgePos)) where
  toFun
    | .apex i => Sum.inl i
    | .hub j => Sum.inr (Sum.inl j)
    | .bridge e pos => Sum.inr (Sum.inr (e, pos))
  invFun
    | Sum.inl i => .apex i
    | Sum.inr (Sum.inl j) => .hub j
    | Sum.inr (Sum.inr (e, pos)) => .bridge e pos
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with i | j | ⟨e, pos⟩ <;> rfl

instance instFintypeEjksVertex (s : ℕ) : Fintype (EjksVertex s) :=
  Fintype.ofEquiv _ (ejksVertexEquiv s).symm

/-- Clique membership `some j` for hub and port vertices, and `none` for apex and subdivision
vertices. -/
def ejksCliqueOf {s : ℕ} : EjksVertex s → Option (Fin (2 * s + 2))
  | .apex _ => none
  | .hub j => some j
  | .bridge e .leftPort => some e.1.1
  | .bridge _ .midSubdiv => none
  | .bridge e .rightPort => some e.1.2

/-- Boolean core adjacency check on `EjksVertex s` (giving `DecidableRel` automatically). -/
def ejksCoreBool {s : ℕ} (u v : EjksVertex s) : Bool :=
  (match u with | .apex _ => true | _ => false) ||
  (match v with | .apex _ => true | _ => false) ||
  (match ejksCliqueOf u, ejksCliqueOf v with
    | some j1, some j2 => decide (j1 = j2)
    | _, _ => false) ||
  (match u, v with
    | .bridge e1 .midSubdiv, .bridge e2 .leftPort => decide (e1 = e2)
    | .bridge e1 .midSubdiv, .bridge e2 .rightPort => decide (e1 = e2)
    | .bridge e1 .leftPort, .bridge e2 .midSubdiv => decide (e1 = e2)
    | .bridge e1 .rightPort, .bridge e2 .midSubdiv => decide (e1 = e2)
    | _, _ => false)

theorem ejksCoreBool_symm {s : ℕ} (u v : EjksVertex s) :
    ejksCoreBool u v = ejksCoreBool v u := by
  cases u with
  | apex i => cases v <;> rfl
  | hub j =>
    cases v with
    | apex _ => rfl
    | hub j2 => simp [ejksCoreBool, ejksCliqueOf, eq_comm]
    | bridge e pos => cases pos <;> simp [ejksCoreBool, ejksCliqueOf, eq_comm]
  | bridge e pos =>
    cases pos <;> cases v with
    | apex _ => rfl
    | hub j2 => simp [ejksCoreBool, ejksCliqueOf, eq_comm]
    | bridge e2 pos2 => cases pos2 <;> simp [ejksCoreBool, ejksCliqueOf, eq_comm]

/-- The hub-augmented Enomoto–Jackson–Katerinis–Saito graph `ejksHubGraph s`. -/
def ejksHubGraph (s : ℕ) : SimpleGraph (EjksVertex s) where
  Adj u v := u ≠ v ∧ ejksCoreBool u v = true
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [ejksCoreBool_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelEjksAdj (s : ℕ) : DecidableRel (ejksHubGraph s).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ejksCoreBool u v = true))

/-- Apex vertex subset `S` of cardinality `s`. -/
def ejksApexSet (s : ℕ) : Finset (EjksVertex s) :=
  Finset.univ.image EjksVertex.apex

/-- Subdivision vertex subset `T` of cardinality `|PairIdx (2 s + 2)|`. -/
def ejksSubdivSet (s : ℕ) : Finset (EjksVertex s) :=
  Finset.univ.image (fun e : PairIdx (2 * s + 2) => EjksVertex.bridge e .midSubdiv)

/-- The `j`-th clique `C_j` (`j : Fin (2 s + 2)`). -/
def ejksCliqueSet (s : ℕ) (j : Fin (2 * s + 2)) : Finset (EjksVertex s) :=
  Finset.univ.filter (fun v => ejksCliqueOf v = some j)

/-- Boolean predicate testing whether a vertex is a port vertex (`.leftPort` or `.rightPort`). -/
def isEjksPort {s : ℕ} : EjksVertex s → Bool
  | .bridge _ .leftPort => true
  | .bridge _ .rightPort => true
  | _ => false

/-- Subset of all `q(q - 1)` port vertices in `ejksHubGraph s`. -/
def ejksPortSet (s : ℕ) : Finset (EjksVertex s) :=
  Finset.univ.filter (fun v => isEjksPort v = true)

@[simp] theorem mem_ejksCliqueSet_iff {s : ℕ} {j : Fin (2 * s + 2)} {v : EjksVertex s} :
    v ∈ ejksCliqueSet s j ↔ ejksCliqueOf v = some j := by
  simp [ejksCliqueSet]

@[simp] theorem mem_ejksPortSet_iff {s : ℕ} {v : EjksVertex s} :
    v ∈ ejksPortSet s ↔ isEjksPort v = true := by
  simp [ejksPortSet]

theorem adj_ejks_mid_left {s : ℕ} (e : PairIdx (2 * s + 2)) :
    (ejksHubGraph s).Adj (.bridge e .midSubdiv) (.bridge e .leftPort) := by
  refine ⟨?_, ?_⟩
  · intro h; injection h with _ hp; cases hp
  · simp [ejksCoreBool, ejksCliqueOf]

theorem adj_ejks_mid_right {s : ℕ} (e : PairIdx (2 * s + 2)) :
    (ejksHubGraph s).Adj (.bridge e .midSubdiv) (.bridge e .rightPort) := by
  refine ⟨?_, ?_⟩
  · intro h; injection h with _ hp; cases hp
  · simp [ejksCoreBool, ejksCliqueOf]

/-- **No-`2`-Factor Theorem for `ejksHubGraph s`**: for every `s : ℕ`, `ejksHubGraph s` violates
Tutte's `2`-factor barrier (`δ(S, T) = 2 s - (2 s + 2) = -2 < 0`) and therefore admits *no
`2`-factor* (and no Hamiltonian cycle). -/
theorem not_hasTwoFactor_ejksHubGraph (s : ℕ) :
    ¬ HasTwoFactor (ejksHubGraph s) := by
  classical
  intro h2F
  set S := ejksApexSet s
  set T := ejksSubdivSet s
  let comps : Finset (Finset (EjksVertex s)) :=
    (Finset.univ : Finset (Fin (2 * s + 2))).image (ejksCliqueSet s)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    rcases Finset.mem_image.mp hvS with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hvT with ⟨e, _, he⟩
    nomatch he
  have hS_card : S.card = s := by
    dsimp [S, ejksApexSet]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  have hclique_inj : Function.Injective (ejksCliqueSet s) := by
    intro j1 j2 heq
    have hmem : EjksVertex.hub j1 ∈ ejksCliqueSet s j1 := by
      simp [ejksCliqueOf]
    rw [heq] at hmem
    simpa [ejksCliqueOf] using hmem
  have hcomp : ComponentPartition (ejksHubGraph s) (S ∪ T) comps := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P hP
      rcases Finset.mem_image.mp hP with ⟨j, _, rfl⟩
      exact ⟨.hub j, by simp [ejksCliqueOf]⟩
    · intro P hP Q hQ hne
      rcases Finset.mem_image.mp hP with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hQ with ⟨j2, _, rfl⟩
      have hjne : j1 ≠ j2 := fun h => hne (congr_arg _ h)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [ejksCliqueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      rw [hv1] at hv2
      exact hjne (Option.some.inj hv2)
    · ext v
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · rintro ⟨P, hP, hvP⟩ (hvS | hvT)
        · rcases Finset.mem_image.mp hP with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp hvS with ⟨i, _, rfl⟩
          simp [ejksCliqueOf] at hvP
        · rcases Finset.mem_image.mp hP with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp hvT with ⟨e, _, rfl⟩
          simp [ejksCliqueOf] at hvP
      · intro hnot
        cases v with
        | apex i =>
          exfalso; exact hnot (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        | hub j =>
          exact ⟨ejksCliqueSet s j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
            by simp [ejksCliqueOf]⟩
        | bridge e pos =>
          cases pos with
          | leftPort =>
            exact ⟨ejksCliqueSet s e.1.1, Finset.mem_image.mpr ⟨e.1.1, Finset.mem_univ _, rfl⟩,
              by simp [ejksCliqueOf]⟩
          | midSubdiv =>
            exfalso; exact hnot (Or.inr (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩))
          | rightPort =>
            exact ⟨ejksCliqueSet s e.1.2, Finset.mem_image.mpr ⟨e.1.2, Finset.mem_univ _, rfl⟩,
              by simp [ejksCliqueOf]⟩
    · intro P hP Q hQ hne u hu v hv hadj
      rcases Finset.mem_image.mp hP with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hQ with ⟨j2, _, rfl⟩
      have hjne : j1 ≠ j2 := fun h => hne (congr_arg _ h)
      simp only [ejksCliqueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have hcore := hadj.2
      cases u with
      | apex _ => simp [ejksCliqueOf] at hu
      | hub _ =>
        simp only [ejksCliqueOf, Option.some.injEq] at hu; subst hu
        cases v with
        | apex _ => simp [ejksCliqueOf] at hv
        | hub _ =>
          simp only [ejksCliqueOf, Option.some.injEq] at hv; subst hv
          simp [ejksCoreBool, ejksCliqueOf, hjne] at hcore
        | bridge e2 pos2 =>
          cases pos2 with
          | leftPort =>
            simp only [ejksCliqueOf, Option.some.injEq] at hv; subst hv
            simp [ejksCoreBool, ejksCliqueOf, hjne] at hcore
          | midSubdiv => simp [ejksCliqueOf] at hv
          | rightPort =>
            simp only [ejksCliqueOf, Option.some.injEq] at hv; subst hv
            simp [ejksCoreBool, ejksCliqueOf, hjne] at hcore
      | bridge e1 pos1 =>
        cases pos1 with
        | midSubdiv => simp [ejksCliqueOf] at hu
        | leftPort =>
          simp only [ejksCliqueOf, Option.some.injEq] at hu; subst hu
          cases v with
          | apex _ => simp [ejksCliqueOf] at hv
          | hub _ =>
            simp only [ejksCliqueOf, Option.some.injEq] at hv; subst hv
            simp [ejksCoreBool, ejksCliqueOf, hjne] at hcore
          | bridge e2 pos2 =>
            cases pos2 with
            | midSubdiv => simp [ejksCliqueOf] at hv
            | leftPort =>
              simp only [ejksCliqueOf, Option.some.injEq] at hv; subst hv
              simp [ejksCoreBool, ejksCliqueOf, hjne] at hcore
            | rightPort =>
              simp only [ejksCliqueOf, Option.some.injEq] at hv; subst hv
              simp [ejksCoreBool, ejksCliqueOf, hjne] at hcore
        | rightPort =>
          simp only [ejksCliqueOf, Option.some.injEq] at hu; subst hu
          cases v with
          | apex _ => simp [ejksCliqueOf] at hv
          | hub _ =>
            simp only [ejksCliqueOf, Option.some.injEq] at hv; subst hv
            simp [ejksCoreBool, ejksCliqueOf, hjne] at hcore
          | bridge e2 pos2 =>
            cases pos2 with
            | midSubdiv => simp [ejksCliqueOf] at hv
            | leftPort =>
              simp only [ejksCliqueOf, Option.some.injEq] at hv; subst hv
              simp [ejksCoreBool, ejksCliqueOf, hjne] at hcore
            | rightPort =>
              simp only [ejksCliqueOf, Option.some.injEq] at hv; subst hv
              simp [ejksCoreBool, ejksCliqueOf, hjne] at hcore
  have hT_deg2 : ∀ t ∈ T, ((Finset.univ \ S).filter ((ejksHubGraph s).Adj t)).card = 2 := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨e, _, rfl⟩
    have hne_lr : (EjksVertex.bridge e .leftPort : EjksVertex s) ≠ .bridge e .rightPort := by
      intro h; nomatch h
    have hset : (Finset.univ \ S).filter ((ejksHubGraph s).Adj (.bridge e .midSubdiv)) =
        {.bridge e .leftPort, .bridge e .rightPort} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hwS, _, hcore⟩
        cases w with
        | apex i =>
          exfalso; exact hwS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        | hub j => simp [ejksCoreBool, ejksCliqueOf] at hcore
        | bridge e2 pos2 =>
          cases pos2 with
          | leftPort =>
            simp only [ejksCoreBool, ejksCliqueOf, Bool.false_or, decide_eq_true_eq] at hcore
            subst hcore; exact Or.inl rfl
          | midSubdiv => simp [ejksCoreBool, ejksCliqueOf] at hcore
          | rightPort =>
            simp only [ejksCoreBool, ejksCliqueOf, Bool.false_or, decide_eq_true_eq] at hcore
            subst hcore; exact Or.inr rfl
      · rintro (rfl | rfl)
        · refine ⟨?_, adj_ejks_mid_left e⟩
          intro hpS; rcases Finset.mem_image.mp hpS with ⟨i, _, hi⟩; cases hi
        · refine ⟨?_, adj_ejks_mid_right e⟩
          intro hpS; rcases Finset.mem_image.mp hpS with ⟨i, _, hi⟩; cases hi
    rw [hset, Finset.card_pair hne_lr]
  have hC_odd : ∀ j : Fin (2 * s + 2),
      dirEdges (ejksHubGraph s) (ejksCliqueSet s j) T = 2 * s + 1 := by
    intro j
    unfold dirEdges
    let others : Finset (Fin (2 * s + 2)) := Finset.univ.erase j
    have hcard_others : others.card = 2 * s + 1 := by
      dsimp [others]
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hcard_others]
    let mkEdge : (k : Fin (2 * s + 2)) → k ∈ others → EjksVertex s × EjksVertex s :=
      fun k hk =>
        have hne : k ≠ j := Finset.ne_of_mem_erase hk
        if hlt : j < k then
          let e : PairIdx (2 * s + 2) := ⟨(j, k), hlt⟩
          (.bridge e .leftPort, .bridge e .midSubdiv)
        else
          let e : PairIdx (2 * s + 2) := ⟨(k, j), lt_of_le_of_ne (le_of_not_gt hlt) hne⟩
          (.bridge e .rightPort, .bridge e .midSubdiv)
    refine (Finset.card_bij mkEdge ?_ ?_ ?_).symm
    · intro k hk
      dsimp [mkEdge]
      split_ifs with hlt
      · simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨by simp [ejksCliqueOf],
          Finset.mem_image.mpr ⟨⟨(j, k), hlt⟩, Finset.mem_univ _, rfl⟩⟩,
          (adj_ejks_mid_left ⟨(j, k), hlt⟩).symm⟩
      · have hne : k ≠ j := Finset.ne_of_mem_erase hk
        set e : PairIdx (2 * s + 2) := ⟨(k, j), lt_of_le_of_ne (le_of_not_gt hlt) hne⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨by simp [e, ejksCliqueOf],
          Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩,
          (adj_ejks_mid_right e).symm⟩
    · intro k1 hk1 k2 hk2 heq
      dsimp [mkEdge] at heq
      split_ifs at heq with h1 h2 h2
      · rcases Prod.mk.inj heq with ⟨_, hmid⟩
        cases hmid; rfl
      · rcases Prod.mk.inj heq with ⟨hport, _⟩
        nomatch hport
      · rcases Prod.mk.inj heq with ⟨hport, _⟩
        nomatch hport
      · rcases Prod.mk.inj heq with ⟨_, hmid⟩
        cases hmid; rfl
    · intro ⟨u, v⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, _, hcore⟩
      rcases Finset.mem_product.mp hprod with ⟨huC, hvT⟩
      simp only [ejksCliqueSet, Finset.mem_filter, Finset.mem_univ, true_and] at huC
      rcases Finset.mem_image.mp hvT with ⟨e, _, rfl⟩
      cases u with
      | apex _ => simp [ejksCliqueOf] at huC
      | hub _ => simp [ejksCoreBool, ejksCliqueOf] at hcore
      | bridge e' pos' =>
        cases pos' with
        | midSubdiv => simp [ejksCliqueOf] at huC
        | leftPort =>
          simp only [ejksCoreBool, ejksCliqueOf, Bool.false_or, decide_eq_true_eq, Option.some.injEq] at hcore huC
          subst hcore; subst huC
          have hk_mem : e'.1.2 ∈ others :=
            Finset.mem_erase.mpr ⟨ne_of_gt e'.2, Finset.mem_univ _⟩
          refine ⟨e'.1.2, hk_mem, ?_⟩
          dsimp [mkEdge]
          split_ifs with hlt
          · rfl
          · exact absurd e'.2 hlt
        | rightPort =>
          simp only [ejksCoreBool, ejksCliqueOf, Bool.false_or, decide_eq_true_eq, Option.some.injEq] at hcore huC
          subst hcore; subst huC
          have hk_mem : e'.1.1 ∈ others :=
            Finset.mem_erase.mpr ⟨ne_of_lt e'.2, Finset.mem_univ _⟩
          refine ⟨e'.1.1, hk_mem, ?_⟩
          dsimp [mkEdge]
          split_ifs with hlt
          · exact absurd (lt_trans e'.2 hlt) (lt_irrefl _)
          · rfl
  have hfilter_all : comps.filter (fun C => Odd (dirEdges (ejksHubGraph s) C T)) = comps := by
    rw [Finset.filter_eq_self]
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨j, _, rfl⟩
    rw [hC_odd j]
    exact ⟨s, rfl⟩
  have hcomps_card : comps.card = 2 * s + 2 := by
    dsimp [comps]
    rw [Finset.card_image_of_injective _ hclique_inj, Finset.card_univ, Fintype.card_fin]
  have hbar := tutte_two_factor_barrier_of_hasTwoFactor h2F hST hcomp
  rw [hfilter_all, hcomps_card, hS_card] at hbar
  have hsum_zero :
      (∑ t ∈ T, ((((Finset.univ \ S).filter ((ejksHubGraph s).Adj t)).card : ℤ) - 2)) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [hT_deg2 t ht]
    norm_num
  rw [hsum_zero, add_zero] at hbar
  omega

/-- Explicit separator `X₀ = S ∪ Ports` of cardinality `4 s² + 7 s + 2` leaving
`2 s² + 5 s + 3` isolated vertices (`Hubs ∪ T`), certifying the exact toughness upper bound
`τ(ejksHubGraph s) ≤ (4 s² + 7 s + 2) / (2 s² + 5 s + 3) < 2`. -/
theorem ejksHubGraph_separator_upper_bound (s : ℕ) :
    ∃ (X₀ : Finset (EjksVertex s)) (parts₀ : Finset (Finset (EjksVertex s))),
      ComponentPartition (ejksHubGraph s) X₀ parts₀ ∧
        X₀.card = 4 * s ^ 2 + 7 * s + 2 ∧
        parts₀.card = 2 * s ^ 2 + 5 * s + 3 ∧
        2 ≤ parts₀.card := by
  classical
  let X₀ := ejksApexSet s ∪ ejksPortSet s
  let rem := (Finset.univ : Finset (EjksVertex s)) \ X₀
  let parts₀ : Finset (Finset (EjksVertex s)) := rem.image (fun v => ({v} : Finset (EjksVertex s)))
  have hdisj_AP : Disjoint (ejksApexSet s) (ejksPortSet s) := by
    rw [Finset.disjoint_left]
    intro v hvA hvP
    rcases Finset.mem_image.mp hvA with ⟨i, _, rfl⟩
    simp [isEjksPort] at hvP
  have hcard_ports : (ejksPortSet s).card = 2 * Fintype.card (PairIdx (2 * s + 2)) := by
    let portMap : PairIdx (2 * s + 2) × Bool → EjksVertex s :=
      fun p => if p.2 then .bridge p.1 .leftPort else .bridge p.1 .rightPort
    have heq : ejksPortSet s = Finset.univ.image portMap := by
      ext v
      simp only [ejksPortSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv
        cases v with
        | apex _ => simp [isEjksPort] at hv
        | hub _ => simp [isEjksPort] at hv
        | bridge e pos =>
          cases pos with
          | leftPort => exact ⟨(e, true), rfl⟩
          | midSubdiv => simp [isEjksPort] at hv
          | rightPort => exact ⟨(e, false), rfl⟩
      · rintro ⟨⟨e, b⟩, rfl⟩
        cases b <;> rfl
    have hinj : Function.Injective portMap := by
      rintro ⟨e1, b1⟩ ⟨e2, b2⟩ h
      cases b1 <;> cases b2 <;> simp only [portMap] at h <;> cases h <;> rfl
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, mul_comm]
  have hpair_val : 2 * Fintype.card (PairIdx (2 * s + 2)) = (2 * s + 2) * (2 * s + 1) :=
    two_mul_card_pairIdx (2 * s + 2)
  have hX0_card : X₀.card = 4 * s ^ 2 + 7 * s + 2 := by
    dsimp [X₀]
    rw [Finset.card_union_of_disjoint hdisj_AP]
    have hA : (ejksApexSet s).card = s := by
      dsimp [ejksApexSet]
      rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    rw [hA, hcard_ports, hpair_val]
    ring
  have huniv_card : Fintype.card (EjksVertex s) =
      s + (2 * s + 2) + 3 * Fintype.card (PairIdx (2 * s + 2)) := by
    rw [Fintype.card_congr (ejksVertexEquiv s)]
    have hbp : Fintype.card BridgePos = 3 := by
      rw [Fintype.card_congr bridgePosEquivFin3, Fintype.card_fin]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, hbp]
    omega
  have hrem_card : rem.card = 2 * s ^ 2 + 5 * s + 3 := by
    dsimp [rem]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X₀), Finset.card_univ, huniv_card, hX0_card]
    have h2 : 2 * Fintype.card (PairIdx (2 * s + 2)) = 4 * s ^ 2 + 6 * s + 2 := by
      calc
        2 * Fintype.card (PairIdx (2 * s + 2)) = (2 * s + 2) * (2 * s + 1) := hpair_val
        _ = 4 * s ^ 2 + 6 * s + 2 := by ring
    omega
  have hparts0_card : parts₀.card = 2 * s ^ 2 + 5 * s + 3 := by
    dsimp [parts₀]
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, hrem_card]
  refine ⟨X₀, parts₀, ⟨?_, ?_, ?_, ?_⟩, hX0_card, hparts0_card, by omega⟩
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨v, _, rfl⟩
    exact Finset.singleton_nonempty v
  · intro P hP Q hQ hne
    rcases Finset.mem_image.mp hP with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hQ with ⟨v, _, rfl⟩
    exact Finset.disjoint_singleton.mpr (fun h => hne (congr_arg _ h))
  · ext v
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨P, hP, hvP⟩
      rcases Finset.mem_image.mp hP with ⟨u, hu, rfl⟩
      rw [Finset.mem_singleton.mp hvP]
      exact hu
    · intro hv
      exact ⟨{v}, Finset.mem_image.mpr ⟨v, hv, rfl⟩, Finset.mem_singleton_self v⟩
  · intro P hP Q hQ _ u hu v hv hadj
    rcases Finset.mem_image.mp hP with ⟨u', hu_rem, rfl⟩
    rcases Finset.mem_image.mp hQ with ⟨v', hv_rem, rfl⟩
    have hu_eq : u' = u := (Finset.mem_singleton.mp hu).symm
    have hv_eq : v' = v := (Finset.mem_singleton.mp hv).symm
    have hadj' : (ejksHubGraph s).Adj u' v' := by rwa [hu_eq, hv_eq]
    clear hu_eq hv_eq hu hv hadj
    have hadj := hadj'
    have hu_not : u' ∉ X₀ := (Finset.mem_sdiff.mp hu_rem).2
    have hv_not : v' ∉ X₀ := (Finset.mem_sdiff.mp hv_rem).2
    rcases hadj with ⟨hne_uv, hcore⟩
    cases u' with
    | apex i =>
      exact hu_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | hub j1 =>
      cases v' with
      | apex i =>
        exact hv_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      | hub j2 =>
        simp only [ejksCoreBool, ejksCliqueOf, Bool.false_or, Bool.or_false,
          decide_eq_true_eq] at hcore
        exact hne_uv (congr_arg _ hcore)
      | bridge e2 pos2 =>
        cases pos2 with
        | leftPort =>
          exact hv_not (Finset.mem_union_right _ (by simp [isEjksPort]))
        | midSubdiv => simp [ejksCoreBool, ejksCliqueOf] at hcore
        | rightPort =>
          exact hv_not (Finset.mem_union_right _ (by simp [isEjksPort]))
    | bridge e1 pos1 =>
      cases pos1 with
      | leftPort =>
        exact hu_not (Finset.mem_union_right _ (by simp [isEjksPort]))
      | rightPort =>
        exact hu_not (Finset.mem_union_right _ (by simp [isEjksPort]))
      | midSubdiv =>
        cases v' with
        | apex i =>
          exact hv_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        | hub _ => simp [ejksCoreBool, ejksCliqueOf] at hcore
        | bridge e2 pos2 =>
          cases pos2 with
          | leftPort =>
            exact hv_not (Finset.mem_union_right _ (by simp [isEjksPort]))
          | midSubdiv => simp [ejksCoreBool, ejksCliqueOf] at hcore
          | rightPort =>
            exact hv_not (Finset.mem_union_right _ (by simp [isEjksPort]))

/-- Sum of squares is bounded by the square of the sum on `ℕ`. -/
theorem sum_sq_le_sq_sum {α : Type*} (I : Finset α) (b : α → ℕ) :
    ∑ i ∈ I, b i * b i ≤ (∑ i ∈ I, b i) * (∑ i ∈ I, b i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x J hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hmul : (b x + ∑ i ∈ J, b i) * (b x + ∑ i ∈ J, b i) =
        b x * b x + 2 * b x * (∑ i ∈ J, b i) + (∑ i ∈ J, b i) * (∑ i ∈ J, b i) := by ring
    rw [hmul]
    omega

/-- Elementary sum-of-squares Turán lemma: for positive integers `a : α → ℕ` (`∀ i ∈ I, 1 ≤ a i`)
on a finite index set `I`, `∑_{i ∈ I} a_i (a_i - 1) ≤ (∑ a_i - |I| + 1) (∑ a_i - |I|)`. -/
theorem sum_choose_two_le_turan {α : Type*} (I : Finset α) (a : α → ℕ)
    (ha : ∀ i ∈ I, 1 ≤ a i) :
    ∑ i ∈ I, a i * (a i - 1) ≤
      ((∑ i ∈ I, a i) - I.card + 1) * ((∑ i ∈ I, a i) - I.card) := by
  let b : α → ℕ := fun i => a i - 1
  have hsum_b : ∑ i ∈ I, b i = (∑ i ∈ I, a i) - I.card := by
    have h1 : ∑ i ∈ I, (b i + 1) = ∑ i ∈ I, a i :=
      Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (ha i hi)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hterm : ∑ i ∈ I, a i * (a i - 1) = ∑ i ∈ I, b i * b i + ∑ i ∈ I, b i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [b]
    have hpos := ha i hi
    cases h : a i with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  have hsq := sum_sq_le_sq_sum I b
  have hgoal : ∑ i ∈ I, b i * b i + ∑ i ∈ I, b i ≤
      (∑ i ∈ I, b i + 1) * (∑ i ∈ I, b i) := by
    have h3 : (∑ i ∈ I, b i + 1) * (∑ i ∈ I, b i) =
        (∑ i ∈ I, b i) * (∑ i ∈ I, b i) + ∑ i ∈ I, b i := by ring
    rw [h3]
    omega
  rwa [← hterm, hsum_b] at hgoal

/-- Pure integer polynomial balance underlying the exact toughness of `ejksHubGraph s` for
`1 ≤ s`, proved via two explicit positive-coefficient polynomial decompositions (`k ≤ 2 s` and
`k = 2 s + 1`). -/
theorem ejks_quadratic_balance (s d k r cT m br intact : ℤ)
    (hs : 1 ≤ s) (hd : 0 ≤ d) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (hcT_le : cT ≤ m) (hm_le : m ≤ br)
    (hq : d + k + r = 2 * s + 2)
    (h2 : 2 ≤ r + cT)
    (hbr : 2 * intact + 2 * br = (2 * s + 2) * (2 * s + 1))
    (htur : 2 * intact ≤ (k + 1) * k)
    (hr0 : r = 0 → k = 0) :
    (4 * s ^ 2 + 7 * s + 2) * (r + cT) ≤ (s + d + br + m) * (2 * s ^ 2 + 5 * s + 3) := by
  set s1 : ℤ := s - 1
  have hs1 : 0 ≤ s1 := sub_nonneg.mpr hs
  have hs_eq : s = s1 + 1 := by dsimp [s1]; ring
  set dm : ℤ := m - cT
  have hdm : 0 ≤ dm := sub_nonneg.mpr hcT_le
  set dbr : ℤ := br - m
  have hdbr : 0 ≤ dbr := sub_nonneg.mpr hm_le
  set dint : ℤ := (k + 1) * k - 2 * intact
  have hdint : 0 ≤ dint := sub_nonneg.mpr htur
  have h2br : 2 * br = 2 * (s1 + 2) * (2 * s1 + 3) - ((k + 1) * k - dint) := by
    have h1 : 2 * s + 2 = 2 * (s1 + 2) := by rw [hs_eq]; ring
    have h2' : 2 * s + 1 = 2 * s1 + 3 := by rw [hs_eq]; ring
    linarith
  have h2m : 2 * m = 2 * br - 2 * dbr := by dsimp [dbr]; ring
  have h2cT : 2 * cT = 2 * br - 2 * dbr - 2 * dm := by dsimp [dbr, dm]; ring
  have hr_eq : r = 2 * s1 + 4 - k - d := by linarith
  by_cases hkle : k ≤ 2 * s1 + 2
  · set g : ℤ := 2 * s1 + 2 - k
    have hg : 0 ≤ g := sub_nonneg.mpr hkle
    have hid :
        2 * ((s + d + br + m) * (2 * s ^ 2 + 5 * s + 3) -
          (4 * s ^ 2 + 7 * s + 2) * (r + cT)) =
        (3 * s1 + 7) * k * g +
        (12 * s1 ^ 2 + 48 * s1 + 46) * d +
        (4 * s1 ^ 2 + 12 * s1 + 6) * dbr +
        (3 * s1 + 7) * dint +
        (8 * s1 ^ 2 + 30 * s1 + 26) * dm +
        (2 * s1 ^ 2 + 7 * s1 + 5) * k := by
      have hg_def : g = 2 * s1 + 2 - k := rfl
      calc
        2 * ((s + d + br + m) * (2 * s ^ 2 + 5 * s + 3) -
            (4 * s ^ 2 + 7 * s + 2) * (r + cT))
          = (2 * s + 2 * d + 2 * br + 2 * m) * (2 * s ^ 2 + 5 * s + 3) -
              (4 * s ^ 2 + 7 * s + 2) * (2 * r + 2 * cT) := by ring
        _ = (2 * (s1 + 1) + 2 * d + (2 * (s1 + 2) * (2 * s1 + 3) - ((k + 1) * k - dint)) +
              ((2 * (s1 + 2) * (2 * s1 + 3) - ((k + 1) * k - dint)) - 2 * dbr)) *
              (2 * (s1 + 1) ^ 2 + 5 * (s1 + 1) + 3) -
              (4 * (s1 + 1) ^ 2 + 7 * (s1 + 1) + 2) *
              (2 * (2 * s1 + 4 - k - d) +
                ((2 * (s1 + 2) * (2 * s1 + 3) - ((k + 1) * k - dint)) - 2 * dbr - 2 * dm)) := by
            rw [h2m, h2cT, h2br, hr_eq, hs_eq]
        _ = (3 * s1 + 7) * k * (2 * s1 + 2 - k) +
              (12 * s1 ^ 2 + 48 * s1 + 46) * d +
              (4 * s1 ^ 2 + 12 * s1 + 6) * dbr +
              (3 * s1 + 7) * dint +
              (8 * s1 ^ 2 + 30 * s1 + 26) * dm +
              (2 * s1 ^ 2 + 7 * s1 + 5) * k := by ring
        _ = _ := by rw [← hg_def]
    have hnn : 0 ≤
        (3 * s1 + 7) * k * g +
        (12 * s1 ^ 2 + 48 * s1 + 46) * d +
        (4 * s1 ^ 2 + 12 * s1 + 6) * dbr +
        (3 * s1 + 7) * dint +
        (8 * s1 ^ 2 + 30 * s1 + 26) * dm +
        (2 * s1 ^ 2 + 7 * s1 + 5) * k := by positivity
    linarith
  · have hkle' : 2 * s1 + 2 < k := lt_of_not_ge hkle
    have hr_pos : 1 ≤ r := by
      by_contra hlt
      have hr_zero : r = 0 := by linarith
      have hk_zero : k = 0 := hr0 hr_zero
      linarith
    have hk_eq : k = 2 * s1 + 3 := by linarith
    have hd_eq : d = 0 := by linarith
    have hr_one : r = 1 := by linarith
    have hcT_one : 1 ≤ cT := by linarith
    have h2cT_val : 2 * cT = dint - 2 * dbr - 2 * dm := by
      rw [h2cT, h2br, hk_eq]
      ring
    set c_slack : ℤ := 2 * cT - 2
    have hc_slack : 0 ≤ c_slack := by dsimp [c_slack]; linarith
    have hdint_eq : dint = 2 + 2 * dbr + 2 * dm + c_slack := by
      dsimp [c_slack]
      linarith
    have hid2 :
        2 * ((s + d + br + m) * (2 * s ^ 2 + 5 * s + 3) -
          (4 * s ^ 2 + 7 * s + 2) * (r + cT)) =
        (3 * s1 + 7) * c_slack +
        (4 * s1 ^ 2 + 18 * s1 + 20) * dbr +
        (8 * s1 ^ 2 + 36 * s1 + 40) * dm +
        (4 * s1 ^ 3 + 14 * s1 ^ 2 + 14 * s1 + 8) := by
      calc
        2 * ((s + d + br + m) * (2 * s ^ 2 + 5 * s + 3) -
            (4 * s ^ 2 + 7 * s + 2) * (r + cT))
          = (2 * s + 2 * d + 2 * br + 2 * m) * (2 * s ^ 2 + 5 * s + 3) -
              (4 * s ^ 2 + 7 * s + 2) * (2 * r + 2 * cT) := by ring
        _ = (2 * (s1 + 1) + 2 * 0 +
              (2 * (s1 + 2) * (2 * s1 + 3) -
                ((2 * s1 + 3 + 1) * (2 * s1 + 3) - (2 + 2 * dbr + 2 * dm + c_slack))) +
              ((2 * (s1 + 2) * (2 * s1 + 3) -
                ((2 * s1 + 3 + 1) * (2 * s1 + 3) - (2 + 2 * dbr + 2 * dm + c_slack))) - 2 * dbr)) *
              (2 * (s1 + 1) ^ 2 + 5 * (s1 + 1) + 3) -
              (4 * (s1 + 1) ^ 2 + 7 * (s1 + 1) + 2) *
              (2 * 1 +
                ((2 * (s1 + 2) * (2 * s1 + 3) -
                  ((2 * s1 + 3 + 1) * (2 * s1 + 3) - (2 + 2 * dbr + 2 * dm + c_slack))) -
                  2 * dbr - 2 * dm)) := by
            rw [h2m, h2cT, h2br, hk_eq, hd_eq, hr_one, hdint_eq, hs_eq]
        _ = (3 * s1 + 7) * c_slack +
              (4 * s1 ^ 2 + 18 * s1 + 20) * dbr +
              (8 * s1 ^ 2 + 36 * s1 + 40) * dm +
              (4 * s1 ^ 3 + 14 * s1 ^ 2 + 14 * s1 + 8) := by ring
    have hnn2 : 0 ≤
        (3 * s1 + 7) * c_slack +
        (4 * s1 ^ 2 + 18 * s1 + 20) * dbr +
        (8 * s1 ^ 2 + 36 * s1 + 40) * dm +
        (4 * s1 ^ 3 + 14 * s1 ^ 2 + 14 * s1 + 8) := by positivity
    linarith

/-- **Exact Closed-Form Toughness Theorem for `ejksHubGraph s`**: for every `s ≥ 1`,
`ejksHubGraph s` is `((4 s² + 7 s + 2) / (2 s² + 5 s + 3))`-tough, establishing an explicit
infinite family of non-Hamiltonian graphs without `2`-factors whose toughness
`2 - (3 s + 4) / (2 s² + 5 s + 3)` approaches `2` from below as `s → +∞`. -/
theorem isTough_ejksHubGraph (s : ℕ) (hs : 1 ≤ s) :
    IsTough ((4 * (s : ℝ) ^ 2 + 7 * (s : ℝ) + 2) / (2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3))
      (ejksHubGraph s) := by
  classical
  intro X parts hp h2
  have hden_pos : (0 : ℝ) < 2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  suffices hnat :
      (4 * s ^ 2 + 7 * s + 2) * parts.card ≤ X.card * (2 * s ^ 2 + 5 * s + 3) by
    exact_mod_cast hnat
  have hapex_sub : ejksApexSet s ⊆ X := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    by_contra hnotX
    obtain ⟨P, hP, hiP⟩ := hp.exists_part_of_not_mem hnotX
    have hgt1 : 1 < parts.card := lt_of_lt_of_le one_lt_two h2
    obtain ⟨Q, hQ, hQP⟩ := Finset.exists_mem_ne hgt1 P
    obtain ⟨v, hvQ⟩ := hp.nonempty_of_mem Q hQ
    have hne_uv : (EjksVertex.apex i : EjksVertex s) ≠ v := fun heq => by
      subst heq
      exact Finset.disjoint_left.mp (hp.pairwise_disjoint P hP Q hQ hQP.symm) hiP hvQ
    have hadj : (ejksHubGraph s).Adj (.apex i) v := ⟨hne_uv, by simp [ejksCoreBool]⟩
    exact hp.no_cross_edges P hP Q hQ hQP.symm _ hiP _ hvQ hadj
  let meetsClique (P : Finset (EjksVertex s)) : Prop :=
    ∃ j : Fin (2 * s + 2), ((ejksCliqueSet s j) \ X ∩ P).Nonempty
  let partsC := parts.filter meetsClique
  let partsT := parts.filter (fun P => ¬ meetsClique P)
  have hparts_sum : parts.card = partsC.card + partsT.card :=
    (Finset.card_filter_add_card_filter_not meetsClique).symm
  let cliquesOf (P : Finset (EjksVertex s)) : Finset (Fin (2 * s + 2)) :=
    Finset.univ.filter (fun j => ((ejksCliqueSet s j) \ X ∩ P).Nonempty)
  have hcliques_nonempty : ∀ P ∈ partsC, 1 ≤ (cliquesOf P).card := by
    intro P hP
    rcases (Finset.mem_filter.mp hP).2 with ⟨j, hj⟩
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hcliques_disj : ∀ P ∈ partsC, ∀ Q ∈ partsC, P ≠ Q →
      Disjoint (cliquesOf P) (cliquesOf Q) := by
    intro P hP Q hQ hne
    rw [Finset.disjoint_left]
    intro j hjP hjQ
    rcases (Finset.mem_filter.mp hjP).2 with ⟨u, hu⟩
    rcases (Finset.mem_filter.mp hjQ).2 with ⟨v, hv⟩
    rcases Finset.mem_inter.mp hu with ⟨huC, huP⟩
    rcases Finset.mem_inter.mp hv with ⟨hvC, hvQ⟩
    have hu_cl := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huC).1).2
    have hv_cl := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvC).1).2
    have hP_mem : P ∈ parts := (Finset.mem_filter.mp hP).1
    have hQ_mem : Q ∈ parts := (Finset.mem_filter.mp hQ).1
    have huv : u ≠ v := fun h => by
      subst h
      exact Finset.disjoint_left.mp (hp.pairwise_disjoint P hP_mem Q hQ_mem hne) huP hvQ
    have hadj : (ejksHubGraph s).Adj u v := by
      refine ⟨huv, ?_⟩
      unfold ejksCoreBool
      rw [hu_cl, hv_cl]
      simp
    exact hp.no_cross_edges P hP_mem Q hQ_mem hne u huP v hvQ hadj
  let survCliques : Finset (Fin (2 * s + 2)) :=
    Finset.univ.filter (fun j => ((ejksCliqueSet s j) \ X).Nonempty)
  have hsurv_eq : partsC.biUnion cliquesOf = survCliques := by
    ext j
    simp only [Finset.mem_biUnion, cliquesOf, Finset.mem_filter, Finset.mem_univ, true_and,
      survCliques]
    constructor
    · rintro ⟨P, _, u, hu⟩
      exact ⟨u, (Finset.mem_inter.mp hu).1⟩
    · rintro ⟨u, hu⟩
      have hu_notX : u ∉ X := (Finset.mem_sdiff.mp hu).2
      obtain ⟨P, hP, huP⟩ := hp.exists_part_of_not_mem hu_notX
      have hu_inter : u ∈ (ejksCliqueSet s j \ X) ∩ P := Finset.mem_inter.mpr ⟨hu, huP⟩
      exact ⟨P, Finset.mem_filter.mpr ⟨hP, j, ⟨u, hu_inter⟩⟩, u, hu_inter⟩
  let q := 2 * s + 2
  set qSurv := survCliques.card
  set r := partsC.card
  have hqSurv_le : qSurv ≤ q := by
    have h1 := Finset.card_le_univ survCliques
    simpa [q] using h1
  have hsum_cliques : ∑ P ∈ partsC, (cliquesOf P).card = qSurv := by
    rw [← Finset.card_biUnion hcliques_disj, hsurv_eq]
  have hr_le_qSurv : r ≤ qSurv := by
    calc
      r = ∑ _ ∈ partsC, 1 := by simp [r]
      _ ≤ ∑ P ∈ partsC, (cliquesOf P).card := Finset.sum_le_sum hcliques_nonempty
      _ = qSurv := hsum_cliques
  let deadHubs : Finset (EjksVertex s) :=
    (Finset.univ \ survCliques).image EjksVertex.hub
  have hdeadHubs_sub : deadHubs ⊆ X := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, hj_sdiff, rfl⟩
    have hj_not : j ∉ survCliques := (Finset.mem_sdiff.mp hj_sdiff).2
    by_contra hnotX
    apply hj_not
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, .hub j, ?_⟩
    exact Finset.mem_sdiff.mpr ⟨by simp [ejksCliqueOf], hnotX⟩
  have hdeadHubs_card : deadHubs.card = q - qSurv := by
    dsimp [deadHubs]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_sdiff_of_subset (Finset.subset_univ survCliques),
      Finset.card_univ, Fintype.card_fin]
  let gadget (e : PairIdx (2 * s + 2)) : Finset (EjksVertex s) :=
    {.bridge e .leftPort, .bridge e .midSubdiv, .bridge e .rightPort}
  let isoBridges : Finset (PairIdx (2 * s + 2)) :=
    Finset.univ.filter (fun e =>
      (EjksVertex.bridge e .midSubdiv : EjksVertex s) ∉ X ∧
      (EjksVertex.bridge e .leftPort : EjksVertex s) ∈ X ∧
      (EjksVertex.bridge e .rightPort : EjksVertex s) ∈ X)
  have hpartsT_le_iso : partsT.card ≤ isoBridges.card := by
    have hpick : ∀ P ∈ partsT, ∃ e ∈ isoBridges,
        (EjksVertex.bridge e .midSubdiv : EjksVertex s) ∈ P := by
      intro P hP
      have hP_parts : P ∈ parts := (Finset.mem_filter.mp hP).1
      have hnot_clique : ¬ meetsClique P := (Finset.mem_filter.mp hP).2
      obtain ⟨v, hvP⟩ := hp.nonempty_of_mem P hP_parts
      have hv_notX : v ∉ X := hp.not_mem_cut_of_mem_part hP_parts hvP
      cases v with
      | apex i =>
        exfalso; exact hv_notX (hapex_sub (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      | hub j =>
        exfalso; apply hnot_clique
        exact ⟨j, ⟨.hub j, Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨by simp [ejksCliqueOf], hv_notX⟩, hvP⟩⟩⟩
      | bridge e pos =>
        cases pos with
        | leftPort =>
          exfalso; apply hnot_clique
          exact ⟨e.1.1, ⟨.bridge e .leftPort, Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨by simp [ejksCliqueOf], hv_notX⟩, hvP⟩⟩⟩
        | rightPort =>
          exfalso; apply hnot_clique
          exact ⟨e.1.2, ⟨.bridge e .rightPort, Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨by simp [ejksCliqueOf], hv_notX⟩, hvP⟩⟩⟩
        | midSubdiv =>
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_notX, ?_, ?_⟩, hvP⟩
          · by_contra h0_notX
            obtain ⟨Q, hQ, h0Q⟩ := hp.exists_part_of_not_mem h0_notX
            have hPQ : P = Q := by
              by_contra hne
              have hadj := adj_ejks_mid_left e
              exact hp.no_cross_edges P hP_parts Q hQ hne _ hvP _ h0Q hadj
            subst hPQ
            apply hnot_clique
            exact ⟨e.1.1, ⟨.bridge e .leftPort, Finset.mem_inter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨by simp [ejksCliqueOf], h0_notX⟩, h0Q⟩⟩⟩
          · by_contra h2_notX
            obtain ⟨Q, hQ, h2Q⟩ := hp.exists_part_of_not_mem h2_notX
            have hPQ : P = Q := by
              by_contra hne
              have hadj := adj_ejks_mid_right e
              exact hp.no_cross_edges P hP_parts Q hQ hne _ hvP _ h2Q hadj
            subst hPQ
            apply hnot_clique
            exact ⟨e.1.2, ⟨.bridge e .rightPort, Finset.mem_inter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨by simp [ejksCliqueOf], h2_notX⟩, h2Q⟩⟩⟩
    choose toIso htoIso using hpick
    let f : {P // P ∈ partsT} → {e // e ∈ isoBridges} :=
      fun P => ⟨toIso P.1 P.2, (htoIso P.1 P.2).1⟩
    have hinj : Function.Injective f := by
      intro P1 P2 heq
      have he : toIso P1.1 P1.2 = toIso P2.1 P2.2 := congr_arg Subtype.val heq
      have hm1 := (htoIso P1.1 P1.2).2
      have hm2 := (htoIso P2.1 P2.2).2
      rw [← he] at hm2
      apply Subtype.ext
      exact hp.part_unique (Finset.mem_filter.mp P1.2).1 (Finset.mem_filter.mp P2.2).1 hm1 hm2
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  let intactBridges : Finset (PairIdx (2 * s + 2)) :=
    Finset.univ.filter (fun e => (gadget e ∩ X) = ∅)
  let brokenBridges : Finset (PairIdx (2 * s + 2)) :=
    Finset.univ.filter (fun e => (gadget e ∩ X).Nonempty)
  have hiso_sub_broken : isoBridges ⊆ brokenBridges := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨.bridge e .leftPort, Finset.mem_inter.mpr ⟨by simp [gadget], he'.2.1⟩⟩⟩
  have hintact_plus_broken :
      intactBridges.card + brokenBridges.card = Fintype.card (PairIdx (2 * s + 2)) := by
    have h := Finset.card_filter_add_card_filter_not
      (fun e : PairIdx (2 * s + 2) => (gadget e ∩ X) = ∅) (s := Finset.univ)
    simpa [intactBridges, brokenBridges, Finset.nonempty_iff_ne_empty] using h
  have htwo_intact :
      2 * intactBridges.card ≤
        ∑ P ∈ partsC, (cliquesOf P).card * ((cliquesOf P).card - 1) := by
    let sameCliquePairs : Finset (Fin (2 * s + 2) × Fin (2 * s + 2)) :=
      partsC.biUnion (fun P => (cliquesOf P ×ˢ cliquesOf P).filter (fun p => p.1 ≠ p.2))
    have hsame_card : sameCliquePairs.card =
        ∑ P ∈ partsC, (cliquesOf P).card * ((cliquesOf P).card - 1) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun P hP => ?_
        set A := cliquesOf P
        have hdiagA : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
          have heqA : (A ×ˢ A).filter (fun p => p.1 = p.2) = A.image (fun a => (a, a)) := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
            constructor
            · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
            · rintro ⟨c, hc, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨⟨hc, hc⟩, rfl⟩
          rw [heqA, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        have hsumA := Finset.card_filter_add_card_filter_not
          (fun p : Fin (2 * s + 2) × Fin (2 * s + 2) => p.1 = p.2) (s := A ×ˢ A)
        rw [hdiagA, Finset.card_product] at hsumA
        have hposA : 1 ≤ A.card := hcliques_nonempty P hP
        have hne_eq : (A ×ˢ A).filter (fun p => p.1 ≠ p.2) =
            (A ×ˢ A).filter (fun p => ¬ p.1 = p.2) := rfl
        rw [hne_eq]
        cases hA : A.card with
        | zero => omega
        | succ m =>
          rw [hA] at hsumA
          simp only [Nat.add_sub_cancel]
          have hm : (m + 1) * (m + 1) = (m + 1) + (m + 1) * m := by ring
          omega
      · intro P hP Q hQ hne
        change Disjoint ((cliquesOf P ×ˢ cliquesOf P).filter (fun p => p.1 ≠ p.2))
          ((cliquesOf Q ×ˢ cliquesOf Q).filter (fun p => p.1 ≠ p.2))
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ haP hbQ
        simp only [Finset.mem_filter, Finset.mem_product] at haP hbQ
        exact Finset.disjoint_left.mp (hcliques_disj P hP Q hQ hne) haP.1.1 hbQ.1.1
    have h2card : 2 * intactBridges.card =
        (intactBridges ×ˢ (Finset.univ : Finset Bool)).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    rw [h2card, ← hsame_card]
    let toOrdered : PairIdx (2 * s + 2) × Bool → Fin (2 * s + 2) × Fin (2 * s + 2) :=
      fun eb => if eb.2 then (eb.1.1.1, eb.1.1.2) else (eb.1.1.2, eb.1.1.1)
    have hinj_ord : Function.Injective toOrdered := by
      rintro ⟨e1, b1⟩ ⟨e2, b2⟩ h
      cases b1 <;> cases b2
      · dsimp [toOrdered] at h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Subtype.ext (Prod.ext h2 h1)) rfl
      · dsimp [toOrdered] at h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        have hlt1 : e1.1.1 < e1.1.2 := e1.2
        have hlt2 : e2.1.1 < e2.1.2 := e2.2
        rw [h2] at hlt1
        rw [← h1] at hlt2
        exact absurd (lt_trans hlt2 hlt1) (lt_irrefl _)
      · dsimp [toOrdered] at h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        have hlt1 : e1.1.1 < e1.1.2 := e1.2
        have hlt2 : e2.1.1 < e2.1.2 := e2.2
        rw [h1] at hlt1
        rw [← h2] at hlt2
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · dsimp [toOrdered] at h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Subtype.ext (Prod.ext h1 h2)) rfl
    rw [← Finset.card_image_of_injective _ hinj_ord]
    refine Finset.card_le_card fun p hmem => ?_
    rcases Finset.mem_image.mp hmem with ⟨⟨e, b⟩, heb, rfl⟩
    have he := (Finset.mem_product.mp heb).1
    have he_emp : gadget e ∩ X = ∅ := (Finset.mem_filter.mp he).2
    have hnot_in : ∀ w ∈ gadget e, w ∉ X := fun w hw hwX =>
      Finset.notMem_empty w (he_emp ▸ Finset.mem_inter.mpr ⟨hw, hwX⟩)
    have h0_notX : (EjksVertex.bridge e .leftPort : EjksVertex s) ∉ X :=
      hnot_in _ (by simp [gadget])
    have h1_notX : (EjksVertex.bridge e .midSubdiv : EjksVertex s) ∉ X :=
      hnot_in _ (by simp [gadget])
    have h2_notX : (EjksVertex.bridge e .rightPort : EjksVertex s) ∉ X :=
      hnot_in _ (by simp [gadget])
    obtain ⟨P, hP, h1P⟩ := hp.exists_part_of_not_mem h1_notX
    obtain ⟨P0, hP0, h0P0⟩ := hp.exists_part_of_not_mem h0_notX
    obtain ⟨P2, hP2, h2P2⟩ := hp.exists_part_of_not_mem h2_notX
    have hP0_eq : P = P0 := by
      by_contra hne
      have hadj := adj_ejks_mid_left e
      exact hp.no_cross_edges P hP P0 hP0 hne _ h1P _ h0P0 hadj
    have hP2_eq : P = P2 := by
      by_contra hne
      have hadj := adj_ejks_mid_right e
      exact hp.no_cross_edges P hP P2 hP2 hne _ h1P _ h2P2 hadj
    subst hP0_eq; subst hP2_eq
    have he1_in : e.1.1 ∈ cliquesOf P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, .bridge e .leftPort,
        Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨by simp [ejksCliqueOf], h0_notX⟩, h0P0⟩⟩
    have he2_in : e.1.2 ∈ cliquesOf P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, .bridge e .rightPort,
        Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨by simp [ejksCliqueOf], h2_notX⟩, h2P2⟩⟩
    have hP_in_C : P ∈ partsC :=
      Finset.mem_filter.mpr ⟨hP, e.1.1, (Finset.mem_filter.mp he1_in).2⟩
    refine Finset.mem_biUnion.mpr ⟨P, hP_in_C, ?_⟩
    cases b <;> simp only [toOrdered, Finset.mem_filter, Finset.mem_product]
    · exact ⟨⟨he2_in, he1_in⟩, ne_of_gt e.2⟩
    · exact ⟨⟨he1_in, he2_in⟩, ne_of_lt e.2⟩
  have hX_lb :
      s + (q - qSurv) + brokenBridges.card + isoBridges.card ≤ X.card := by
    let gadgetHits : Finset (EjksVertex s) :=
      Finset.univ.biUnion (fun e => gadget e ∩ X)
    have hd_AD : Disjoint (ejksApexSet s) deadHubs := by
      rw [Finset.disjoint_left]
      intro v hvA hvD
      rcases Finset.mem_image.mp hvA with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hvD with ⟨j, _, he⟩
      nomatch he
    have hd_AG : Disjoint (ejksApexSet s ∪ deadHubs) gadgetHits := by
      rw [Finset.disjoint_left]
      intro v hvAD hvG
      rcases Finset.mem_biUnion.mp hvG with ⟨e, _, hv_int⟩
      have hvg := (Finset.mem_inter.mp hv_int).1
      simp only [gadget, Finset.mem_insert, Finset.mem_singleton] at hvg
      rcases hvg with rfl | rfl | rfl <;>
      · rcases Finset.mem_union.mp hvAD with hvA | hvD
        · rcases Finset.mem_image.mp hvA with ⟨i, _, hi⟩; nomatch hi
        · rcases Finset.mem_image.mp hvD with ⟨j, _, hj⟩; nomatch hj
    have hsub_all : (ejksApexSet s ∪ deadHubs) ∪ gadgetHits ⊆ X := by
      rw [Finset.union_subset_iff, Finset.union_subset_iff]
      refine ⟨⟨hapex_sub, hdeadHubs_sub⟩, ?_⟩
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨e, _, hvX⟩
      exact (Finset.mem_inter.mp hvX).2
    have hcard_ADG : ((ejksApexSet s ∪ deadHubs) ∪ gadgetHits).card ≤ X.card :=
      Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hd_AG, Finset.card_union_of_disjoint hd_AD] at hcard_ADG
    have hA_card : (ejksApexSet s).card = s := by
      dsimp [ejksApexSet]
      rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    have hgad_disj : ∀ e1 ∈ (Finset.univ : Finset (PairIdx (2 * s + 2))),
        ∀ e2 ∈ (Finset.univ : Finset (PairIdx (2 * s + 2))), e1 ≠ e2 →
          Disjoint (gadget e1 ∩ X) (gadget e2 ∩ X) := by
      intro e1 _ e2 _ hne
      refine Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left ?_
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [gadget, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h <;> cases h <;> exact hne rfl
    have hgad_sum : gadgetHits.card = ∑ e : PairIdx (2 * s + 2), (gadget e ∩ X).card :=
      Finset.card_biUnion hgad_disj
    have hgad_lb : brokenBridges.card + isoBridges.card ≤
        ∑ e : PairIdx (2 * s + 2), (gadget e ∩ X).card := by
      have h1 : ∀ e : PairIdx (2 * s + 2),
          (if e ∈ brokenBridges then 1 else 0) + (if e ∈ isoBridges then 1 else 0) ≤
            (gadget e ∩ X).card := by
        intro e
        by_cases hiso : e ∈ isoBridges
        · have hbr : e ∈ brokenBridges := hiso_sub_broken hiso
          simp only [hbr, hiso, ↓reduceIte]
          have hiso' := (Finset.mem_filter.mp hiso).2
          let p0 : EjksVertex s := .bridge e .leftPort
          let p2 : EjksVertex s := .bridge e .rightPort
          have hne02 : p0 ≠ p2 := by dsimp [p0, p2]; intro h; injection h with _ hp; cases hp
          have hpair_sub : ({p0, p2} : Finset (EjksVertex s)) ⊆ gadget e ∩ X := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨by simp [gadget, p0], hiso'.2.1⟩
            · exact Finset.mem_inter.mpr ⟨by simp [gadget, p2], hiso'.2.2⟩
          have hc2 := Finset.card_le_card hpair_sub
          rwa [Finset.card_pair hne02] at hc2
        · by_cases hbr : e ∈ brokenBridges
          · simp only [hbr, hiso, ↓reduceIte, add_zero]
            exact Finset.card_pos.mpr (Finset.mem_filter.mp hbr).2
          · simp only [hbr, hiso, ↓reduceIte]
            exact Nat.zero_le _
      have hsum_ind := Finset.sum_le_sum (s := Finset.univ) fun e _ => h1 e
      rw [Finset.sum_add_distrib] at hsum_ind
      have hs1 : (∑ e : PairIdx (2 * s + 2), if e ∈ brokenBridges then 1 else 0) =
          brokenBridges.card := by simp
      have hs2 : (∑ e : PairIdx (2 * s + 2), if e ∈ isoBridges then 1 else 0) =
          isoBridges.card := by simp
      omega
    rw [hA_card, hdeadHubs_card, hgad_sum] at hcard_ADG
    omega
  have hturan_raw := sum_choose_two_le_turan partsC (fun P => (cliquesOf P).card) hcliques_nonempty
  rw [hsum_cliques] at hturan_raw
  have h2intact_le : 2 * intactBridges.card ≤ (qSurv - r + 1) * (qSurv - r) :=
    le_trans htwo_intact hturan_raw
  have h2pair : 2 * Fintype.card (PairIdx (2 * s + 2)) = (2 * s + 2) * (2 * s + 1) :=
    two_mul_card_pairIdx (2 * s + 2)
  set mIso := isoBridges.card
  set cT := partsT.card
  have hmIso_le_br : mIso ≤ brokenBridges.card := Finset.card_le_card hiso_sub_broken
  have hX_lbZ : (s : ℤ) + ((q : ℤ) - (qSurv : ℤ)) + (brokenBridges.card : ℤ) + (mIso : ℤ) ≤
      (X.card : ℤ) := by
    have hz : ((q - qSurv : ℕ) : ℤ) = (q : ℤ) - (qSurv : ℤ) := Nat.cast_sub hqSurv_le
    have hle : ((s + (q - qSurv) + brokenBridges.card + mIso : ℕ) : ℤ) ≤ (X.card : ℤ) :=
      Nat.cast_le.mpr hX_lb
    push_cast [hz] at hle
    exact hle
  have h2intact_Z : 2 * (intactBridges.card : ℤ) ≤
      ((qSurv : ℤ) - (r : ℤ) + 1) * ((qSurv : ℤ) - (r : ℤ)) := by
    have hsub : ((qSurv - r : ℕ) : ℤ) = (qSurv : ℤ) - (r : ℤ) := Nat.cast_sub hr_le_qSurv
    have hleZ : ((2 * intactBridges.card : ℕ) : ℤ) ≤
        (((qSurv - r + 1) * (qSurv - r) : ℕ) : ℤ) := Nat.cast_le.mpr h2intact_le
    push_cast [hsub] at hleZ
    exact hleZ
  have hparts_Z : (parts.card : ℤ) = (r : ℤ) + (cT : ℤ) := by exact_mod_cast hparts_sum
  have hcT_le_Z : (cT : ℤ) ≤ (mIso : ℤ) := Nat.cast_le.mpr hpartsT_le_iso
  have hmIso_le_Z : (mIso : ℤ) ≤ (brokenBridges.card : ℤ) := Nat.cast_le.mpr hmIso_le_br
  have h2br_Z : 2 * (intactBridges.card : ℤ) + 2 * (brokenBridges.card : ℤ) =
      (2 * (s : ℤ) + 2) * (2 * (s : ℤ) + 1) := by
    have h1 : 2 * intactBridges.card + 2 * brokenBridges.card = (2 * s + 2) * (2 * s + 1) := by
      omega
    exact_mod_cast h1
  have h2_Z : (2 : ℤ) ≤ (parts.card : ℤ) := Nat.ofNat_le_cast.mpr h2
  have hq_def : (q : ℤ) = 2 * (s : ℤ) + 2 := by simp [q]
  have hd_nn : (0 : ℤ) ≤ (q : ℤ) - (qSurv : ℤ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hqSurv_le)
  have hk_nn : (0 : ℤ) ≤ (qSurv : ℤ) - (r : ℤ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hr_le_qSurv)
  have hcT_nn : (0 : ℤ) ≤ (cT : ℤ) := Nat.cast_nonneg _
  have hs_nn : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg _
  suffices hgoalZ :
      (4 * (s : ℤ) ^ 2 + 7 * (s : ℤ) + 2) * (parts.card : ℤ) ≤
        (X.card : ℤ) * (2 * (s : ℤ) ^ 2 + 5 * (s : ℤ) + 3) by
    exact_mod_cast hgoalZ
  have hsZ : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hr_nn : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg _
  have hq_balance :
      ((q : ℤ) - (qSurv : ℤ)) + ((qSurv : ℤ) - (r : ℤ)) + (r : ℤ) = 2 * (s : ℤ) + 2 := by
    linarith [hq_def]
  have h2_rcT : (2 : ℤ) ≤ (r : ℤ) + (cT : ℤ) := by linarith [h2_Z, hparts_Z]
  have hr0_imp : (r : ℤ) = 0 → (qSurv : ℤ) - (r : ℤ) = 0 := by
    intro hrZ
    have hr_nat : r = 0 := by exact_mod_cast hrZ
    have hemp : partsC = ∅ := Finset.card_eq_zero.mp hr_nat
    have hqs0 : qSurv = 0 := by rw [← hsum_cliques, hemp, Finset.sum_empty]
    simp [hr_nat, hqs0]
  have hbal := ejks_quadratic_balance (s : ℤ) ((q : ℤ) - (qSurv : ℤ)) ((qSurv : ℤ) - (r : ℤ))
    (r : ℤ) (cT : ℤ) (mIso : ℤ) (brokenBridges.card : ℤ) (intactBridges.card : ℤ)
    hsZ hd_nn hk_nn hr_nn hcT_le_Z hmIso_le_Z hq_balance h2_rcT h2br_Z h2intact_Z hr0_imp
  have hdenZ_nn : (0 : ℤ) ≤ 2 * (s : ℤ) ^ 2 + 5 * (s : ℤ) + 3 := by positivity
  have hX_mul :
      ((s : ℤ) + ((q : ℤ) - (qSurv : ℤ)) + (brokenBridges.card : ℤ) + (mIso : ℤ)) *
        (2 * (s : ℤ) ^ 2 + 5 * (s : ℤ) + 3) ≤
      (X.card : ℤ) * (2 * (s : ℤ) ^ 2 + 5 * (s : ℤ) + 3) :=
    mul_le_mul_of_nonneg_right hX_lbZ hdenZ_nn
  rw [hparts_Z]
  exact le_trans hbal hX_mul

/-- **Sharpness of Enomoto–Jackson–Katerinis–Saito's `2`-Toughness Threshold (`1985`)**:
for every `ε > 0`, there exists `s ≥ 1` such that `ejksHubGraph s` is `(2 - ε)`-tough yet has
no `2`-factor (and hence is non-Hamiltonian). -/
theorem ejks_two_minus_eps_no_two_factor {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 1 ≤ s ∧ IsTough (2 - ε) (ejksHubGraph s) ∧ ¬ HasTwoFactor (ejksHubGraph s) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  let s : ℕ := max 1 N
  have hs1 : 1 ≤ s := le_max_left 1 N
  have hsN : (N : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (le_max_right 1 N)
  have h2eps : 2 / ε < (s : ℝ) := lt_of_lt_of_le hN hsN
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hs1)
  have hden_pos : (0 : ℝ) < 2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3 := by positivity
  have hgap :
      2 - ε ≤ (4 * (s : ℝ) ^ 2 + 7 * (s : ℝ) + 2) / (2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3) := by
    rw [le_div_iff₀ hden_pos]
    have hmul : 2 < ε * (s : ℝ) := by linarith [(div_lt_iff₀ hε).mp h2eps]
    have h3s4 : 3 * (s : ℝ) + 4 ≤ ε * (2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3) := by
      have hdiff : 2 * (2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3) - (3 * (s : ℝ) + 4) * (s : ℝ) =
          (s : ℝ) ^ 2 + 6 * (s : ℝ) + 6 := by ring
      have hnn : (0 : ℝ) ≤ (s : ℝ) ^ 2 + 6 * (s : ℝ) + 6 := by positivity
      have hle1 : (3 * (s : ℝ) + 4) * (s : ℝ) ≤ 2 * (2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3) := by
        linarith
      have hle2 : 2 * (2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3) ≤
          (ε * (s : ℝ)) * (2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3) :=
        mul_le_mul_of_nonneg_right (le_of_lt hmul) (le_of_lt hden_pos)
      have hle3 : (3 * (s : ℝ) + 4) * (s : ℝ) ≤
          (ε * (2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3)) * (s : ℝ) := by
        calc
          (3 * (s : ℝ) + 4) * (s : ℝ) ≤ 2 * (2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3) := hle1
          _ ≤ (ε * (s : ℝ)) * (2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3) := hle2
          _ = (ε * (2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 3)) * (s : ℝ) := by ring
      exact le_of_mul_le_mul_right hle3 hs_pos
    linarith
  refine ⟨s, hs1, ?_, not_hasTwoFactor_ejksHubGraph s⟩
  exact IsTough.of_le hgap (isTough_ejksHubGraph s hs1)

end EjksHubFamily

end TruthMines.ChvatalToughnessRelaxations
