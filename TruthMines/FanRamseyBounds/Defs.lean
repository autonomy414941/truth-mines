import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

namespace TruthMines.FanRamseyBounds

/-- The fan graph `F_k = K_1 + k K_2` (a hub vertex adjacent to `k` pairwise disjoint edges)
occurs as a subgraph of `G`. -/
def HasFan {V : Type*} (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (hub : V) (a b : Fin k → V),
    Function.Injective a ∧
    Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧
    (∀ i, a i ≠ hub ∧ b i ≠ hub) ∧
    (∀ i, G.Adj hub (a i) ∧ G.Adj hub (b i) ∧ G.Adj (a i) (b i))

/-- A `SimpleGraph (Fin N)` witnesses `R(F_{k1}, F_{k2}) > N` when `G` is `F_{k1}`-free
and its complement `Gᶜ` is `F_{k2}`-free. -/
def IsFanRamseyWitness (k1 k2 N : ℕ) (G : SimpleGraph (Fin N)) : Prop :=
  ¬ HasFan k1 G ∧ ¬ HasFan k2 Gᶜ

/-- Construct a `SimpleGraph (Fin N)` from a symmetric, irreflexive boolean adjacency table. -/
def graphOfAdj {N : ℕ} (adj : Fin N → Fin N → Bool)
    (h_symm : ∀ u v, adj u v = adj v u)
    (h_loopless : ∀ u, adj u u = false) : SimpleGraph (Fin N) where
  Adj u v := adj u v = true
  symm := ⟨fun _ _ h => by rw [← h_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [h_loopless u] at h; exact Bool.false_ne_true h⟩

/-- Boolean complement adjacency table. -/
def complAdj {N : ℕ} (adj : Fin N → Fin N → Bool) (u v : Fin N) : Bool :=
  (u != v) && !(adj u v)

lemma complAdj_symm {N : ℕ} (adj : Fin N → Fin N → Bool)
    (h_symm : ∀ u v, adj u v = adj v u) (u v : Fin N) :
    complAdj adj u v = complAdj adj v u := by
  simp [complAdj, bne_comm, h_symm u v]

lemma complAdj_loopless {N : ℕ} (adj : Fin N → Fin N → Bool) (u : Fin N) :
    complAdj adj u u = false := by
  simp [complAdj]

lemma compl_graphOfAdj {N : ℕ} (adj : Fin N → Fin N → Bool)
    (h_symm : ∀ u v, adj u v = adj v u)
    (h_loopless : ∀ u, adj u u = false) :
    (graphOfAdj adj h_symm h_loopless)ᶜ =
      graphOfAdj (complAdj adj) (complAdj_symm adj h_symm) (complAdj_loopless adj) := by
  ext u v
  simp [SimpleGraph.compl_adj, graphOfAdj, complAdj, bne_iff_ne]

/-- Neighborhood vertices placed in the cover set `U` for `hub`. -/
def hubCoverSet {N : ℕ} (adj : Fin N → Fin N → Bool) (hub : Fin N)
    (uMask : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun w => adj hub w && uMask w)

/-- Remaining neighborhood vertices outside `U` for `hub`. -/
def hubRemSet {N : ℕ} (adj : Fin N → Fin N → Bool) (hub : Fin N)
    (uMask : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun w => adj hub w && !uMask w)

/-- Tutte–Berge partition certificate check for a single hub vertex:
verifies that `U` and the `comp`-labeled components of `N(hub) \ U` have no cross-edges
and satisfy `|U| + ∑ c < N, ⌊|C_c| / 2⌋ < k`. -/
def checkHubFree (N k : ℕ) (adj : Fin N → Fin N → Bool) (hub : Fin N)
    (uMask : Fin N → Bool) (comp : Fin N → ℕ) : Bool :=
  let rem := hubRemSet adj hub uMask
  let U := hubCoverSet adj hub uMask
  let h_lt := decide (∀ w ∈ rem, comp w < N)
  let h_nc := decide (∀ x ∈ rem, ∀ y ∈ rem, adj x y = true → comp x = comp y)
  let h_bd := decide (U.card + (Finset.range N).sum (fun c => (rem.filter (fun w => comp w == c)).card / 2) < k)
  h_lt && h_nc && h_bd

private lemma card_two_le_of_inj_pair {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (f g : α → β)
    (hf_inj : Function.Injective f) (hg_inj : Function.Injective g)
    (h_disj : ∀ i j, f i ≠ g j)
    (hf_mem : ∀ i ∈ S, f i ∈ T) (hg_mem : ∀ i ∈ S, g i ∈ T) :
    2 * S.card ≤ T.card := by
  have h1 : (S.image f).card = S.card := Finset.card_image_of_injective S hf_inj
  have h2 : (S.image g).card = S.card := Finset.card_image_of_injective S hg_inj
  have hdisj : Disjoint (S.image f) (S.image g) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
    exact h_disj i j hj.symm
  have hsub : S.image f ∪ S.image g ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hf_mem i hi
    · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hg_mem i hi
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, h1, h2] at hle
  omega

theorem no_fan_of_checkHubFree {N k : ℕ} (adj : Fin N → Fin N → Bool)
    (h_symm : ∀ u v, adj u v = adj v u)
    (h_loopless : ∀ u, adj u u = false)
    (cert : Fin N → (Fin N → Bool) × (Fin N → ℕ))
    (h_all : ∀ hub, checkHubFree N k adj hub (cert hub).1 (cert hub).2 = true) :
    ¬ HasFan k (graphOfAdj adj h_symm h_loopless) := by
  rintro ⟨hub, a, b, ha_inj, hb_inj, hab_disj, _, h_edges⟩
  have hchk := h_all hub
  simp only [checkHubFree, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨h_lt, h_nc⟩, h_bd⟩
  set uMask := (cert hub).1
  set comp := (cert hub).2
  set U := hubCoverSet adj hub uMask
  set rem := hubRemSet adj hub uMask
  set SU : Finset (Fin k) := Finset.univ.filter (fun i => uMask (a i) || uMask (b i))
  set Srem : Finset (Fin k) := Finset.univ.filter (fun i => !(uMask (a i) || uMask (b i)))
  have h_part : SU.card + Srem.card = k := by
    have hdisj : Disjoint SU Srem := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [SU, Srem, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      rw [hi1] at hi2
      exact Bool.false_ne_true hi2
    have hunion : SU ∪ Srem = Finset.univ := by
      ext i
      simp only [SU, Srem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases uMask (a i) || uMask (b i) <;> simp
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  let pickU : Fin k → Fin N := fun i => if uMask (a i) then a i else b i
  have h_SU_le : SU.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn pickU
    · intro i hi
      simp only [Finset.mem_coe, SU, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true] at hi
      have he := h_edges i
      simp only [graphOfAdj] at he
      simp only [Finset.mem_coe, U, hubCoverSet, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
      dsimp only [pickU]
      by_cases ha : uMask (a i) = true
      · simp [ha, he.1]
      · have hb : uMask (b i) = true := by
          rcases hi with h | h
          · exact absurd h ha
          · exact h
        simp [ha, hb, he.2.1]
    · intro i hi j hj hij
      dsimp only [pickU] at hij
      by_cases hai : uMask (a i) = true <;> by_cases haj : uMask (a j) = true
      · simp [hai, haj] at hij; exact ha_inj hij
      · simp [hai, haj] at hij; exact absurd hij (hab_disj i j)
      · simp [hai, haj] at hij; exact absurd hij.symm (hab_disj j i)
      · simp [hai, haj] at hij; exact hb_inj hij
  have ha_rem : ∀ i ∈ Srem, a i ∈ rem := by
    intro i hi
    simp only [Srem, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true', Bool.or_eq_false_iff] at hi
    have he := h_edges i
    simp only [graphOfAdj] at he
    simp [rem, hubRemSet, he.1, hi.1]
  have hb_rem : ∀ i ∈ Srem, b i ∈ rem := by
    intro i hi
    simp only [Srem, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true', Bool.or_eq_false_iff] at hi
    have he := h_edges i
    simp only [graphOfAdj] at he
    simp [rem, hubRemSet, he.2.1, hi.2]
  have h_Srem_sum : Srem.card = (Finset.range N).sum (fun c => (Srem.filter (fun i => comp (a i) == c)).card) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, beq_iff_eq]
      constructor
      · intro hi
        exact ⟨comp (a i), h_lt (a i) (ha_rem i hi), hi, rfl⟩
      · rintro ⟨c, _, hi, _⟩
        exact hi
    · intro c1 _ c2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, beq_iff_eq] at hi1 hi2
      exact hne (hi1.2.symm.trans hi2.2)
  have h_Srem_le : Srem.card ≤ (Finset.range N).sum (fun c => (rem.filter (fun w => comp w == c)).card / 2) := by
    rw [h_Srem_sum]
    apply Finset.sum_le_sum
    intro c _
    have h2 : 2 * (Srem.filter (fun i => comp (a i) == c)).card ≤ (rem.filter (fun w => comp w == c)).card := by
      apply card_two_le_of_inj_pair a b ha_inj hb_inj hab_disj
      · intro i hi
        simp only [Finset.mem_filter, beq_iff_eq] at hi ⊢
        exact ⟨ha_rem i hi.1, hi.2⟩
      · intro i hi
        simp only [Finset.mem_filter, beq_iff_eq] at hi ⊢
        have ha_m := ha_rem i hi.1
        have hb_m := hb_rem i hi.1
        have he := h_edges i
        simp only [graphOfAdj] at he
        have hcomp := h_nc (a i) ha_m (b i) hb_m he.2.2
        exact ⟨hb_m, hcomp.symm.trans hi.2⟩
    omega
  omega

theorem isFanRamseyWitness_of_cert {N k1 k2 : ℕ} (adj : Fin N → Fin N → Bool)
    (h_symm : ∀ u v, adj u v = adj v u)
    (h_loopless : ∀ u, adj u u = false)
    (certG : Fin N → (Fin N → Bool) × (Fin N → ℕ))
    (certGc : Fin N → (Fin N → Bool) × (Fin N → ℕ))
    (hG : ∀ hub, checkHubFree N k1 adj hub (certG hub).1 (certG hub).2 = true)
    (hGc : ∀ hub, checkHubFree N k2 (complAdj adj) hub (certGc hub).1 (certGc hub).2 = true) :
    IsFanRamseyWitness k1 k2 N (graphOfAdj adj h_symm h_loopless) := by
  refine ⟨no_fan_of_checkHubFree adj h_symm h_loopless certG hG, ?_⟩
  rw [compl_graphOfAdj adj h_symm h_loopless]
  exact no_fan_of_checkHubFree (complAdj adj) (complAdj_symm adj h_symm) (complAdj_loopless adj) certGc hGc

end TruthMines.FanRamseyBounds
