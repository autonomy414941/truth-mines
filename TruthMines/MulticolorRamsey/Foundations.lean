module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Foundations for Multicolor Classical Ramsey Upper Bounds

This module defines symmetric `r`-colorings of complete graphs `K_n`, monochromatic cliques,
avoiding colorings, and the classical multicolor Ramsey upper-bound predicate
`RamseyUpperBound t n` (`R(t₀, …, t_{r-1}) ≤ n`).

We prove from first principles:
* monotonicity in the vertex count and invariance under color permutations;
* base cases for clique thresholds `≤ 1` and elimination of colors with clique threshold `2`;
* the general prescribed common-neighborhood cap inequality outside a root set;
* the general `r`-color Greenwood–Gleason neighborhood recurrence and its parity handshake
  refinement (strict improvement by `1` whenever the recurrence order minus `1` is odd and at
  least one sub-bound is even);
* unconditional elementary Ramsey upper bounds `R(3, 3) ≤ 6`, `R(3, 4) ≤ 9`, `R(3, 5) ≤ 14`,
  `R(4, 4) ≤ 18`, `R(3, 3, 3) ≤ 17`, and `R(3, 3, 3, 3) ≤ 66`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.MulticolorRamsey

open scoped BigOperators

/-- A symmetric `r`-coloring of the edges of the complete graph on `Fin n`
(diagonal values are ignored by off-diagonal clique and degree predicates). -/
def IsSymmetricColoring {n r : ℕ} (c : Fin n → Fin n → Fin r) : Prop :=
  ∀ u v : Fin n, c u v = c v u

/-- `HasMonochromaticClique c col m` holds when `Fin n` contains a subset `S` of cardinality `m`
all of whose pairs of distinct vertices receive color `col`. -/
def HasMonochromaticClique {n r : ℕ} (c : Fin n → Fin n → Fin r) (col : Fin r) (m : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = m ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = col

/-- `IsAvoidingColoring c t` holds when `c` is symmetric and avoids a monochromatic `K_{t col}`
in every color `col : Fin r`. -/
def IsAvoidingColoring {n r : ℕ} (c : Fin n → Fin n → Fin r) (t : Fin r → ℕ) : Prop :=
  IsSymmetricColoring c ∧ ∀ col : Fin r, ¬ HasMonochromaticClique c col (t col)

/-- `RamseyUpperBound t n` expresses `R(t₀, …, t_{r-1}) ≤ n`: every symmetric `r`-coloring of
the complete graph on `n` vertices contains a monochromatic clique of size `t col` in some
color `col`. -/
def RamseyUpperBound {r : ℕ} (t : Fin r → ℕ) (n : ℕ) : Prop :=
  ∀ c : Fin n → Fin n → Fin r, IsSymmetricColoring c →
    ∃ col : Fin r, HasMonochromaticClique c col (t col)

theorem ramseyUpperBound_congr {r n m : ℕ} {s t : Fin r → ℕ}
    (hst : ∀ i, s i = t i) (hnm : n ≤ m) (h : RamseyUpperBound s n) :
    RamseyUpperBound t m := by
  have heq : s = t := funext hst
  rw [← heq]
  exact ramseyUpperBound_mono_order hnm h
where
  ramseyUpperBound_mono_order {r n m : ℕ} {t : Fin r → ℕ}
      (hnm : n ≤ m) (h : RamseyUpperBound t n) : RamseyUpperBound t m := by
    intro c hsym
    let emb : Fin n ↪ Fin m := Fin.castLEEmb hnm
    let cSub : Fin n → Fin n → Fin r := fun u v => c (emb u) (emb v)
    have hsymSub : IsSymmetricColoring cSub := fun u v => hsym (emb u) (emb v)
    obtain ⟨col, S, hcard, hmono⟩ := h cSub hsymSub
    refine ⟨col, S.map emb, ?_, ?_⟩
    · rw [Finset.card_map, hcard]
    · intro u hu v hv huv
      rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
      exact hmono u' hu' v' hv' (fun heq => huv (congrArg emb heq))

/-- Monotonicity of `RamseyUpperBound` in the host order `n ≤ m`. -/
theorem ramseyUpperBound_mono_order {r n m : ℕ} {t : Fin r → ℕ}
    (hnm : n ≤ m) (h : RamseyUpperBound t n) :
    RamseyUpperBound t m :=
  ramseyUpperBound_congr (fun _ => rfl) hnm h

theorem not_isAvoidingColoring_of_ramseyUpperBound {n r : ℕ} {t : Fin r → ℕ}
    (h : RamseyUpperBound t n) (c : Fin n → Fin n → Fin r) :
    ¬ IsAvoidingColoring c t := by
  rintro ⟨hsym, havoid⟩
  obtain ⟨col, hclq⟩ := h c hsym
  exact havoid col hclq

theorem ramseyUpperBound_of_not_avoiding {n r : ℕ} {t : Fin r → ℕ}
    (h : ∀ c : Fin n → Fin n → Fin r, IsAvoidingColoring c t → False) :
    RamseyUpperBound t n := by
  intro c hsym
  by_contra hno
  push Not at hno
  exact h c ⟨hsym, hno⟩

/-- Monotonicity of `RamseyUpperBound` under pointwise smaller target clique sizes. -/
theorem ramseyUpperBound_mono_tuple {r n : ℕ} {s t : Fin r → ℕ}
    (hst : ∀ i, s i ≤ t i) (h : RamseyUpperBound t n) :
    RamseyUpperBound s n := by
  intro c hsym
  obtain ⟨col, S, hcard, hmono⟩ := h c hsym
  have hle : s col ≤ S.card := by rw [hcard]; exact hst col
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨col, T, hTcard, fun u hu v hv huv => hmono u (hTS hu) v (hTS hv) huv⟩

/-- Invariance of `RamseyUpperBound` under arbitrary permutation of color indices. -/
theorem ramseyUpperBound_perm {r n : ℕ} {t : Fin r → ℕ} (σ : Equiv.Perm (Fin r))
    (h : RamseyUpperBound t n) :
    RamseyUpperBound (t ∘ σ) n := by
  intro c hsym
  let c' : Fin n → Fin n → Fin r := fun u v => σ (c u v)
  have hsym' : IsSymmetricColoring c' := fun u v => by simp [c', hsym u v]
  obtain ⟨col, S, hcard, hmono⟩ := h c' hsym'
  refine ⟨σ.symm col, S, ?_, ?_⟩
  · simpa using hcard
  · intro u hu v hv huv
    have h1 : σ (c u v) = col := hmono u hu v hv huv
    simp [← h1]

/-- Base case: if `t col = 0` for some color `col`, `RamseyUpperBound t n` holds for all `n`. -/
theorem ramseyUpperBound_of_eq_zero {r n : ℕ} {t : Fin r → ℕ} (col : Fin r) (hzero : t col = 0) :
    RamseyUpperBound t n := by
  intro _ _
  exact ⟨col, ∅, by simp [hzero], fun _ hu => (Finset.notMem_empty _ hu).elim⟩

/-- Base case: if `t col ≤ 1` for some color `col` and `1 ≤ n`, `RamseyUpperBound t n` holds. -/
theorem ramseyUpperBound_of_le_one {r n : ℕ} {t : Fin r → ℕ} (col : Fin r)
    (hle : t col ≤ 1) (hn : 1 ≤ n) :
    RamseyUpperBound t n := by
  rcases Nat.eq_zero_or_pos (t col) with hzero | _
  · exact ramseyUpperBound_of_eq_zero col hzero
  · have hone : t col = 1 := by omega
    intro _ _
    let baseVertex : Fin n := ⟨0, hn⟩
    refine ⟨col, {baseVertex}, by simp [hone], ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_singleton] at hu hv
    exact False.elim (huv (hu.trans hv.symm))

/-- Single-color bound: for `r = 1`, `RamseyUpperBound ![m] m` holds because the entire vertex
set `Finset.univ : Finset (Fin m)` is monochromatic in color `0`. -/
theorem ramseyUpperBound_single_color (m : ℕ) :
    RamseyUpperBound ![m] m := by
  intro c _
  refine ⟨0, Finset.univ, by simp, ?_⟩
  intro u _ v _ _
  exact Subsingleton.elim (c u v) 0

/-- Elimination of a threshold-`2` color in the final slot: if `t (Fin.last r) = 2` and `1 ≤ r`,
then `RamseyUpperBound (t ∘ Fin.castSucc) n` implies `RamseyUpperBound t n`. -/
theorem ramseyUpperBound_drop_last_two {r n : ℕ} (hr : 1 ≤ r) {t : Fin (r + 1) → ℕ}
    (htwo : t (Fin.last r) = 2)
    (hsub : RamseyUpperBound (fun i : Fin r => t i.castSucc) n) :
    RamseyUpperBound t n := by
  intro c hsym
  by_cases hex : ∃ u v : Fin n, u ≠ v ∧ c u v = Fin.last r
  · obtain ⟨u, v, huv, hc⟩ := hex
    refine ⟨Fin.last r, {u, v}, ?_, ?_⟩
    · rw [Finset.card_pair huv, htwo]
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hc
      · rw [hsym]; exact hc
      · exact (hxy rfl).elim
  · push Not at hex
    let dflt : Fin r := ⟨0, hr⟩
    let proj : Fin (r + 1) → Fin r := fun col =>
      if hlt : col.val < r then ⟨col.val, hlt⟩ else dflt
    let c' : Fin n → Fin n → Fin r := fun u v => proj (c u v)
    have hsym' : IsSymmetricColoring c' := fun u v => by simp [c', hsym u v]
    obtain ⟨col, S, hcard, hmono⟩ := hsub c' hsym'
    refine ⟨col.castSucc, S, hcard, ?_⟩
    intro u hu v hv huv
    have hne : c u v ≠ Fin.last r := hex u v huv
    have hlt : (c u v).val < r := by
      have h1 := (c u v).isLt
      have h2 : (c u v).val ≠ r := fun heq => hne (Fin.ext heq)
      omega
    have hm := hmono u hu v hv huv
    have hproj : proj (c u v) = ⟨(c u v).val, hlt⟩ := by dsimp [proj]; split_ifs; rfl
    rw [show c' u v = proj (c u v) from rfl, hproj] at hm
    apply Fin.ext
    simpa using congrArg Fin.val hm

/-- Decrement `t` by `1` at color `i`, keeping all other entries unchanged. -/
def decrementAt {r : ℕ} (t : Fin r → ℕ) (i : Fin r) : Fin r → ℕ :=
  fun j => if j = i then t j - 1 else t j

/-- Restricted coloring on a `Finset` `S : Finset (Fin n)`, indexed via `Fin S.card`. -/
theorem card_lt_of_subset_avoiding {n r B : ℕ} {c : Fin n → Fin n → Fin r} {t' : Fin r → ℕ}
    (hB : RamseyUpperBound t' B)
    (hsym : IsSymmetricColoring c)
    (S : Finset (Fin n))
    (hno : ∀ col : Fin r, ¬ ∃ K : Finset (Fin n), K ⊆ S ∧ K.card = t' col ∧
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → c u v = col) :
    S.card < B := by
  by_contra hge
  push Not at hge
  have hB_S : RamseyUpperBound t' S.card := ramseyUpperBound_mono_order hge hB
  let equivS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let cS : Fin S.card → Fin S.card → Fin r := fun i j => c (equivS i).val (equivS j).val
  have hsymS : IsSymmetricColoring cS := fun i j => hsym _ _
  obtain ⟨col, KSub, hKcard, hKmono⟩ := hB_S cS hsymS
  let embS : Fin S.card ↪ Fin n :=
    ⟨fun i => (equivS i).val, fun i j hij => equivS.injective (Subtype.ext hij)⟩
  refine hno col ⟨KSub.map embS, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact (equivS i).property
  · rw [Finset.card_map, hKcard]
  · intro u hu v hv huv
    rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨j, hj, rfl⟩
    exact hKmono i hi j hj (fun heq => huv (congrArg embS heq))

/-- **General Subset Extension Cap Lemma**:
Let `c` be an avoiding symmetric `r`-coloring of `K_n` for `t`. Suppose `S : Finset (Fin n)` is a
vertex set such that for every color `col`, there exists a monochromatic `col`-clique `Q col`
disjoint from `S`, where every vertex of `Q col` sends only `col`-colored edges to every vertex
of `S`. Then `S` avoids `t' col := t col - (Q col).card` in every color `col`, and consequently
`RamseyUpperBound t' B` implies `S.card < B`. -/
theorem subset_card_lt_of_clique_extensions {n r B : ℕ} {c : Fin n → Fin n → Fin r}
    {t : Fin r → ℕ} (havoid : IsAvoidingColoring c t)
    (S : Finset (Fin n))
    (Q : Fin r → Finset (Fin n))
    (hdisj : ∀ col, Disjoint (Q col) S)
    (hQclq : ∀ col, ∀ u ∈ Q col, ∀ v ∈ Q col, u ≠ v → c u v = col)
    (hQS : ∀ col, ∀ u ∈ Q col, ∀ w ∈ S, c u w = col)
    (hB : RamseyUpperBound (fun col => t col - (Q col).card) B) :
    S.card < B := by
  refine card_lt_of_subset_avoiding hB havoid.1 S ?_
  intro col ⟨K, hKS, hKcard, hKmono⟩
  have hdisjK : Disjoint (Q col) K := Disjoint.mono_right hKS (hdisj col)
  have hQlt : (Q col).card < t col := by
    by_contra hge
    push Not at hge
    obtain ⟨Q', hQ'sub, hQ'card⟩ := Finset.exists_subset_card_eq (n := t col) hge
    exact havoid.2 col ⟨Q', hQ'card, fun u hu v hv huv => hQclq col u (hQ'sub hu) v (hQ'sub hv) huv⟩
  refine havoid.2 col ⟨Q col ∪ K, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisjK, hKcard]
    omega
  · intro u hu v hv huv
    simp only [Finset.mem_union] at hu hv
    rcases hu with huQ | huK <;> rcases hv with hvQ | hvK
    · exact hQclq col u huQ v hvQ huv
    · exact hQS col u huQ v (hKS hvK)
    · rw [havoid.1 u v]; exact hQS col v hvQ u (hKS huK)
    · exact hKmono u huK v hvK huv

/-- Color-`col` open neighborhood of `v` in `K_n` under coloring `c`. -/
def colorNeighborhood {n r : ℕ} (c : Fin n → Fin n → Fin r) (v : Fin n) (col : Fin r) :
    Finset (Fin n) :=
  Finset.univ.filter (fun u => u ≠ v ∧ c v u = col)

/-- Color-`col` degree of `v` in `K_n` under coloring `c`. -/
def colorDegree {n r : ℕ} (c : Fin n → Fin n → Fin r) (v : Fin n) (col : Fin r) : ℕ :=
  (colorNeighborhood c v col).card

/-- The color degrees of any vertex `v` in `K_n` sum to `n - 1`. -/
theorem sum_colorDegree {n r : ℕ} (c : Fin n → Fin n → Fin r) (v : Fin n) :
    ∑ col : Fin r, colorDegree c v col = n - 1 := by
  unfold colorDegree colorNeighborhood
  have hpart : (Finset.univ.erase v).card =
      ∑ col : Fin r, ((Finset.univ.erase v).filter (fun u => c v u = col)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hui huj
      simp only [Finset.mem_filter] at hui huj
      exact hij (hui.2.symm.trans huj.2)
  have heq : ∀ col : Fin r,
      (Finset.univ.filter (fun u => u ≠ v ∧ c v u = col)) =
        (Finset.univ.erase v).filter (fun u => c v u = col) := by
    intro col; ext u; simp [and_comm]
  simp_rw [heq]
  rw [← hpart, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- Single-vertex degree cap: in an avoiding coloring, `colorDegree c v col < B` whenever
`RamseyUpperBound (decrementAt t col) B` holds. -/
theorem colorDegree_lt_of_avoiding {n r B : ℕ} {c : Fin n → Fin n → Fin r} {t : Fin r → ℕ}
    (havoid : IsAvoidingColoring c t) (v : Fin n) (col : Fin r)
    (hB : RamseyUpperBound (decrementAt t col) B) :
    colorDegree c v col < B := by
  let Q : Fin r → Finset (Fin n) := fun j => if j = col then {v} else ∅
  have hsub : (fun j => t j - (Q j).card) = decrementAt t col := by
    funext j
    by_cases hj : j = col
    · subst hj; simp [Q, decrementAt]
    · simp [Q, decrementAt, hj]
  refine subset_card_lt_of_clique_extensions havoid (colorNeighborhood c v col) Q ?_ ?_ ?_
    (by rw [hsub]; exact hB)
  · intro j
    by_cases hj : j = col
    · subst hj
      simp only [Q, ↓reduceIte, Finset.disjoint_singleton_left, colorNeighborhood,
        Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hne; exact (hne rfl).elim
    · simp [Q, hj]
  · intro j u hu w hw huw
    by_cases hj : j = col
    · subst hj
      simp only [Q, ↓reduceIte, Finset.mem_singleton] at hu hw
      exact (huw (hu.trans hw.symm)).elim
    · simp [Q, hj] at hu
  · intro j u hu w hw
    by_cases hj : j = col
    · subst hj
      simp only [Q, ↓reduceIte, Finset.mem_singleton] at hu
      subst hu
      exact (Finset.mem_filter.mp hw).2.2
    · simp [Q, hj] at hu

/-- **General `r`-Color Greenwood–Gleason Neighborhood Recurrence**:
If `1 ≤ r` and `RamseyUpperBound (decrementAt t i) (B i)` holds with `1 ≤ B i` for every color
`i : Fin r`, then `RamseyUpperBound t (2 + ∑ i, B i - r)` holds. -/
theorem ramseyUpperBound_recurrence {r : ℕ} (_hr : 1 ≤ r) {t B : Fin r → ℕ}
    (hB : ∀ i : Fin r, RamseyUpperBound (decrementAt t i) (B i))
    (hBpos : ∀ i : Fin r, 1 ≤ B i) :
    RamseyUpperBound t (2 + (∑ i : Fin r, B i) - r) := by
  set n := 2 + (∑ i : Fin r, B i) - r
  have hsum_ge : r ≤ ∑ i : Fin r, B i := by
    calc r = ∑ _ : Fin r, 1 := by simp
      _ ≤ ∑ i : Fin r, B i := Finset.sum_le_sum fun i _ => hBpos i
  have hn_ge : 2 ≤ n := by omega
  refine ramseyUpperBound_of_not_avoiding fun c havoid => ?_
  let baseVertex : Fin n := ⟨0, by omega⟩
  have hdeg : ∀ i : Fin r, colorDegree c baseVertex i ≤ B i - 1 := by
    intro i
    have hlt := colorDegree_lt_of_avoiding havoid baseVertex i (hB i)
    omega
  have hsum := sum_colorDegree c baseVertex
  have hle : ∑ i : Fin r, colorDegree c baseVertex i ≤ ∑ i : Fin r, (B i - 1) :=
    Finset.sum_le_sum fun i _ => hdeg i
  have hsumB : ∑ i : Fin r, (B i - 1) = (∑ i : Fin r, B i) - r := by
    have hadd : (∑ i : Fin r, (B i - 1)) + ∑ _ : Fin r, 1 = ∑ i : Fin r, B i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by have := hBpos i; omega
    have hones : (∑ _ : Fin r, (1 : ℕ)) = r := by simp
    rw [hones] at hadd
    omega
  omega

/-- Handshake lemma for a single color class in a symmetric coloring of `K_n`: the sum of
color-`col` degrees over all vertices is even. -/
theorem even_sum_colorDegree {n r : ℕ} {c : Fin n → Fin n → Fin r}
    (hsym : IsSymmetricColoring c) (col : Fin r) :
    (∑ v : Fin n, colorDegree c v col) % 2 = 0 := by
  let P : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ c p.1 p.2 = col)
  have hsum_eq : ∑ v : Fin n, colorDegree c v col = P.card := by
    unfold colorDegree colorNeighborhood
    let rowSet : Fin n → Finset (Fin n × Fin n) := fun v =>
      P.filter (fun p => p.1 = v)
    have hcard_row : ∀ v : Fin n,
        (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ c v u = col)).card = (rowSet v).card := by
      intro v
      refine Finset.card_bij (fun u _ => (v, u)) ?_ ?_ ?_
      · intro u hu
        have hu' : u ≠ v ∧ c v u = col := (Finset.mem_filter.mp hu).2
        simp only [rowSet, P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hu'.1.symm, hu'.2⟩, trivial⟩
      · intro _ _ _ _ h; exact (Prod.mk.inj h).2
      · intro ⟨v', u⟩ hp
        simp only [rowSet, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hne, hc⟩, rfl⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne.symm, hc⟩, rfl⟩
    simp_rw [hcard_row]
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨v, u⟩
      simp [rowSet]
    · intro vLeft _ vRight _ hne
      change Disjoint (rowSet vLeft) (rowSet vRight)
      rw [Finset.disjoint_left]
      intro p hpLeft hpRight
      have eLeft := (Finset.mem_filter.mp hpLeft).2
      have eRight := (Finset.mem_filter.mp hpRight).2
      exact hne (eLeft.symm.trans eRight)
  rw [hsum_eq]
  let upper : Finset (Fin n × Fin n) := P.filter (fun p => p.1 < p.2)
  let lower : Finset (Fin n × Fin n) := P.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint upper lower := by
    rw [Finset.disjoint_left]
    intro p hLeft hRight
    exact Nat.lt_asymm (Finset.mem_filter.mp hLeft).2 (Finset.mem_filter.mp hRight).2
  have hunion : P = upper ∪ lower := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, upper, lower, Finset.mem_filter, P]
    constructor
    · rintro ⟨_, huv, hc⟩
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · left; exact ⟨⟨Finset.mem_univ _, huv, hc⟩, hlt⟩
      · exact (huv rfl).elim
      · right; exact ⟨⟨Finset.mem_univ _, huv, hc⟩, hgt⟩
    · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
  have hcard_eq : upper.card = lower.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [upper, lower, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.1.symm, (hsym u v).symm.trans hp.1.2⟩, hp.2⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      cases h; rfl
    · intro ⟨u, v⟩ hp
      refine ⟨(v, u), ?_, rfl⟩
      simp only [upper, lower, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.1.symm, (hsym u v).symm.trans hp.1.2⟩, hp.2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
  omega

/-- **General `r`-Color Parity Handshake Refinement** (Greenwood–Gleason 1955):
When `RamseyUpperBound (decrementAt t i) (B i)` holds with `1 ≤ B i` for each `i`,
the order `n := 1 + (∑ i, B i) - r` is odd, and `B pivotColor` is even for at least one color
`pivotColor`, `RamseyUpperBound t n` holds (improving the naive recurrence by `1`). -/
theorem ramseyUpperBound_parity_recurrence {r : ℕ} {t B : Fin r → ℕ}
    (hB : ∀ i : Fin r, RamseyUpperBound (decrementAt t i) (B i))
    (hBpos : ∀ i : Fin r, 1 ≤ B i)
    (pivotColor : Fin r) (hevenB : B pivotColor % 2 = 0)
    (hoddN : (1 + (∑ i : Fin r, B i) - r) % 2 = 1) :
    RamseyUpperBound t (1 + (∑ i : Fin r, B i) - r) := by
  set n := 1 + (∑ i : Fin r, B i) - r
  have hsum_ge : r ≤ ∑ i : Fin r, B i := by
    calc r = ∑ _ : Fin r, 1 := by simp
      _ ≤ ∑ i : Fin r, B i := Finset.sum_le_sum fun i _ => hBpos i
  have hsumB : ∑ i : Fin r, (B i - 1) = (∑ i : Fin r, B i) - r := by
    have hadd : (∑ i : Fin r, (B i - 1)) + ∑ _ : Fin r, 1 = ∑ i : Fin r, B i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by have := hBpos i; omega
    have hones : (∑ _ : Fin r, (1 : ℕ)) = r := by simp
    rw [hones] at hadd
    omega
  refine ramseyUpperBound_of_not_avoiding fun c havoid => ?_
  have hdeg_le : ∀ (v : Fin n) (i : Fin r), colorDegree c v i ≤ B i - 1 := by
    intro v i
    have hlt := colorDegree_lt_of_avoiding havoid v i (hB i)
    omega
  have hdeg_eq : ∀ v : Fin n, colorDegree c v pivotColor = B pivotColor - 1 := by
    intro v
    have hsum_v : ∑ i : Fin r, colorDegree c v i = ∑ i : Fin r, (B i - 1) := by
      rw [sum_colorDegree, hsumB]
      omega
    by_contra hne
    have hlt_piv : colorDegree c v pivotColor < B pivotColor - 1 :=
      lt_of_le_of_ne (hdeg_le v pivotColor) hne
    have hlt_sum : ∑ i : Fin r, colorDegree c v i < ∑ i : Fin r, (B i - 1) :=
      Finset.sum_lt_sum (fun i _ => hdeg_le v i) ⟨pivotColor, Finset.mem_univ pivotColor, hlt_piv⟩
    omega
  have hevenSum := even_sum_colorDegree havoid.1 pivotColor
  have hconst : ∑ v : Fin n, colorDegree c v pivotColor = n * (B pivotColor - 1) := by
    simp [hdeg_eq]
  rw [hconst, Nat.mul_mod] at hevenSum
  have hposPiv := hBpos pivotColor
  have hmodB : (B pivotColor - 1) % 2 = 1 := by omega
  have hmodN : n % 2 = 1 := hoddN
  rw [hmodN, hmodB] at hevenSum
  omega

/-! ## Unconditional Elementary Ramsey Upper Bounds -/

/-- Helper for two-color `![a, 2] ≤ a`. -/
theorem ramsey_pair_two_right (a : ℕ) : RamseyUpperBound ![a, 2] a := by
  refine ramseyUpperBound_drop_last_two (by decide) rfl ?_
  exact ramseyUpperBound_congr (fun i => by fin_cases i; rfl) (le_refl a)
    (ramseyUpperBound_single_color a)

/-- Helper for two-color `![2, b] ≤ b`. -/
theorem ramsey_pair_two_left (b : ℕ) : RamseyUpperBound ![2, b] b := by
  exact ramseyUpperBound_congr (fun i => by fin_cases i <;> rfl) (le_refl b)
    (ramseyUpperBound_perm (Equiv.swap (0 : Fin 2) 1) (ramsey_pair_two_right b))

/-- Unconditional proof of `R(3, 3) ≤ 6`. -/
theorem ramsey_two_triangles : RamseyUpperBound ![3, 3] 6 := by
  refine ramseyUpperBound_congr (fun _ => rfl) (by decide : 2 + (∑ i : Fin 2, ![3, 3] i) - 2 ≤ 6) ?_
  refine ramseyUpperBound_recurrence (r := 2) (by decide) (t := ![3, 3]) (B := ![3, 3])
    ?_ (fun i => by fin_cases i <;> decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 3)
      (ramsey_pair_two_left 3)
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 3)
      (ramsey_pair_two_right 3)

/-- Unconditional proof of `R(3, 4) ≤ 9` via the parity handshake refinement (`4` is even, `9` is odd). -/
theorem ramsey_triangle_four_clique : RamseyUpperBound ![3, 4] 9 := by
  refine ramseyUpperBound_congr (fun _ => rfl) (by decide : 1 + (∑ i : Fin 2, ![4, 6] i) - 2 ≤ 9) ?_
  refine ramseyUpperBound_parity_recurrence (r := 2) (t := ![3, 4]) (B := ![4, 6])
    ?_ (fun i => by fin_cases i <;> decide) 0 (by decide) (by decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 4)
      (ramsey_pair_two_left 4)
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 6)
      ramsey_two_triangles

/-- Unconditional proof of `R(4, 3) ≤ 9`. -/
theorem ramsey_four_clique_triangle : RamseyUpperBound ![4, 3] 9 :=
  ramseyUpperBound_congr (fun i => by fin_cases i <;> rfl) (le_refl 9)
    (ramseyUpperBound_perm (Equiv.swap (0 : Fin 2) 1) ramsey_triangle_four_clique)

/-- Unconditional proof of `R(3, 5) ≤ 14`. -/
theorem ramsey_triangle_five_clique : RamseyUpperBound ![3, 5] 14 := by
  refine ramseyUpperBound_congr (fun _ => rfl) (by decide : 2 + (∑ i : Fin 2, ![5, 9] i) - 2 ≤ 14) ?_
  refine ramseyUpperBound_recurrence (r := 2) (by decide) (t := ![3, 5]) (B := ![5, 9])
    ?_ (fun i => by fin_cases i <;> decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 5)
      (ramsey_pair_two_left 5)
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 9)
      ramsey_triangle_four_clique

/-- Unconditional proof of `R(4, 4) ≤ 18`. -/
theorem ramsey_two_four_cliques : RamseyUpperBound ![4, 4] 18 := by
  refine ramseyUpperBound_congr (fun _ => rfl) (by decide : 2 + (∑ i : Fin 2, ![9, 9] i) - 2 ≤ 18) ?_
  refine ramseyUpperBound_recurrence (r := 2) (by decide) (t := ![4, 4]) (B := ![9, 9])
    ?_ (fun i => by fin_cases i <;> decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 9)
      ramsey_triangle_four_clique
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 9)
      ramsey_four_clique_triangle

/-- Unconditional proof of `R(3, 3, 3) ≤ 17`. -/
theorem ramsey_three_triangles : RamseyUpperBound ![3, 3, 3] 17 := by
  have hlast : RamseyUpperBound ![3, 3, 2] 6 := by
    refine ramseyUpperBound_drop_last_two (r := 2) (t := ![3, 3, 2]) (by decide) rfl ?_
    exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 6) ramsey_two_triangles
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 2 + (∑ i : Fin 3, ![6, 6, 6] i) - 3 ≤ 17) ?_
  refine ramseyUpperBound_recurrence (r := 3) (by decide) (t := ![3, 3, 3]) (B := ![6, 6, 6])
    ?_ (fun i => by fin_cases i <;> decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 6)
      (ramseyUpperBound_perm (Equiv.swap (0 : Fin 3) 2) hlast)
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 6)
      (ramseyUpperBound_perm (Equiv.swap (1 : Fin 3) 2) hlast)
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 6) hlast

/-- Unconditional proof of `R(3, 3, 3, 3) ≤ 66` from `R(3, 3, 3) ≤ 17`. -/
theorem ramsey_four_triangles_elementary : RamseyUpperBound ![3, 3, 3, 3] 66 := by
  have hlast : RamseyUpperBound ![3, 3, 3, 2] 17 := by
    refine ramseyUpperBound_drop_last_two (r := 3) (t := ![3, 3, 3, 2]) (by decide) rfl ?_
    exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 17) ramsey_three_triangles
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 2 + (∑ i : Fin 4, ![17, 17, 17, 17] i) - 4 ≤ 66) ?_
  refine ramseyUpperBound_recurrence (r := 4) (by decide) (t := ![3, 3, 3, 3])
    (B := ![17, 17, 17, 17]) ?_ (fun i => by fin_cases i <;> decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 17)
      (ramseyUpperBound_perm (Equiv.swap (0 : Fin 4) 3) hlast)
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 17)
      (ramseyUpperBound_perm (Equiv.swap (1 : Fin 4) 3) hlast)
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 17)
      (ramseyUpperBound_perm (Equiv.swap (2 : Fin 4) 3) hlast)
  · exact ramseyUpperBound_congr (fun j => by fin_cases j <;> rfl) (le_refl 17) hlast

end TruthMines.MulticolorRamsey
