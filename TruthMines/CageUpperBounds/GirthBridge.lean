import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sort

/-!
# Symmetric Cayley Graphs and Non-Backtracking Girth Certification

This module formalizes canonical `(k, g)`-cage order upper bounds over `Mathlib`'s `SimpleGraph`,
constructs symmetric finite Cayley graphs `cayleyGraph S`, proves `k`-regularity and
left-translation automorphism invariance, and establishes a Cayley girth bridge theorem:

* **Non-backtracking half-girth bridge (`le_egirth_of_nbWords_nodup`)**: If all non-backtracking
  words of length at most `d` over a symmetric generating list `S` have pairwise distinct group
  products, then `(2 * d + 1 : ℕ∞) ≤ (cayleyGraph S h_one h_symm).egirth`.
* **Bipartite even-girth half-word bridge (`le_egirth_even_of_bipartite_nbWords_nodup`)**: If
  right-multiplication by every `s ∈ S` flips a boolean vertex parity `par` and all
  non-backtracking words of length at most `d` over `S` have pairwise distinct group products,
  then `(2 * d + 2 : ℕ∞) ≤ (cayleyGraph S h_one h_symm).egirth`.
* **Exact girth witness (`egirth_eq_and_girth_eq_of_cycleSteps`)**: Combining the lower bound
  `(2 * d + 1 : ℕ∞) ≤ Γ.egirth` with an explicit closed step list of length `g ≥ 3` whose edges
  and tail support are duplicate-free certifies both `Γ.egirth = g` and `Γ.girth = g`.
-/

namespace TruthMines.CageUpperBounds

/-! ### Canonical `(k, g)`-Graph and Cage Order Upper-Bound Definitions -/

/-- A finite simple graph `Γ` is a connected `(k, g)`-graph if it is connected, `k`-regular
(`∀ v, Γ.degree v = k`), and has exact girth `Γ.girth = g`. -/
def IsRegularGirthGraph {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (k g : ℕ) : Prop :=
  Γ.Connected ∧ Γ.IsRegularOfDegree k ∧ Γ.girth = g

/-- Upper bound `n(k, g) ≤ n` on the `(k, g)`-cage order: there exists a finite connected
`k`-regular simple graph of exact girth `g` on at most `n` vertices. -/
def CageOrderUpperBound (k g n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Γ : SimpleGraph V) (_ : DecidableRel Γ.Adj),
    Fintype.card V ≤ n ∧ IsRegularGirthGraph Γ k g

/-- Lower bound `n(k, g) ≥ m` (optimality / non-existence below `m`) on the `(k, g)`-cage order:
every finite `k`-regular simple graph of exact girth `g` has at least `m` vertices. -/
def CageOrderLowerBound (k g m : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj],
    Γ.IsRegularOfDegree k → Γ.girth = g → m ≤ Fintype.card V

/-! ### Symmetric Cayley Graphs -/

section Cayley

/-- The right Cayley simple graph of a group `G` with respect to an identity-free, inverse-closed
generating list `S`: vertices `u, v` are adjacent iff `u⁻¹ * v ∈ S`. -/
def cayleyGraph {G : Type*} [Group G] (S : List G) (h_one : (1 : G) ∉ S)
    (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph G where
  Adj u v := u⁻¹ * v ∈ S
  symm := ⟨fun _ _ huv => by simpa [mul_inv_rev] using h_symm _ huv⟩
  loopless := ⟨fun u hu => h_one (by simpa using hu)⟩

instance cayleyGraphDecidableAdj {G : Type*} [Group G] [DecidableEq G]
    (S : List G) (h_one : (1 : G) ∉ S) (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) :
    DecidableRel (cayleyGraph S h_one h_symm).Adj :=
  fun u v => inferInstanceAs (Decidable (u⁻¹ * v ∈ S))

/-- Left multiplication by `g : G` is a graph automorphism of `cayleyGraph S`. -/
def cayleyMulLeftIso {G : Type*} [Group G] (S : List G) (h_one : (1 : G) ∉ S)
    (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) (g : G) :
    cayleyGraph S h_one h_symm ≃g cayleyGraph S h_one h_symm where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := by
    intro u v
    change (g * u)⁻¹ * (g * v) ∈ S ↔ u⁻¹ * v ∈ S
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem cayleyGraph_isRegular {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (S : List G) (h_one : (1 : G) ∉ S) (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) (h_nodup : S.Nodup) :
    (cayleyGraph S h_one h_symm).IsRegularOfDegree S.length := by
  intro u
  let emb : G ↪ G := ⟨fun s => u * s, mul_right_injective u⟩
  have hfin : (cayleyGraph S h_one h_symm).neighborFinset u = S.toFinset.map emb := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simp only [cayleyGraph, Finset.mem_map, List.mem_toFinset, emb, Function.Embedding.coeFn_mk]
    constructor
    · intro hv
      exact ⟨u⁻¹ * v, hv, mul_inv_cancel_left u v⟩
    · rintro ⟨s, hs, rfl⟩
      simpa using hs
  rw [SimpleGraph.degree, hfin, Finset.card_map, List.toFinset_card_of_nodup h_nodup]

theorem cayley_reachable_one_of_mem {G : Type*} [Group G]
    (S : List G) (h_one : (1 : G) ∉ S) (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) {s : G} (hs : s ∈ S) :
    (cayleyGraph S h_one h_symm).Reachable 1 s :=
  SimpleGraph.Adj.reachable (by simpa [cayleyGraph] using hs)

theorem cayley_reachable_mul {G : Type*} [Group G]
    (S : List G) (h_one : (1 : G) ∉ S) (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) {x y : G}
    (hx : (cayleyGraph S h_one h_symm).Reachable 1 x)
    (hy : (cayleyGraph S h_one h_symm).Reachable 1 y) :
    (cayleyGraph S h_one h_symm).Reachable 1 (x * y) := by
  have hy' : (cayleyGraph S h_one h_symm).Reachable (x * 1) (x * y) :=
    hy.map (cayleyMulLeftIso S h_one h_symm x).toHom
  rw [mul_one] at hy'
  exact hx.trans hy'

theorem cayley_reachable_inv {G : Type*} [Group G]
    (S : List G) (h_one : (1 : G) ∉ S) (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) {x : G}
    (hx : (cayleyGraph S h_one h_symm).Reachable 1 x) :
    (cayleyGraph S h_one h_symm).Reachable 1 x⁻¹ := by
  have hx' : (cayleyGraph S h_one h_symm).Reachable (x⁻¹ * 1) (x⁻¹ * x) :=
    hx.map (cayleyMulLeftIso S h_one h_symm x⁻¹).toHom
  rw [mul_one, inv_mul_cancel] at hx'
  exact hx'.symm

theorem cayley_reachable_pow {G : Type*} [Group G]
    (S : List G) (h_one : (1 : G) ∉ S) (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) {x : G}
    (hx : (cayleyGraph S h_one h_symm).Reachable 1 x) (k : ℕ) :
    (cayleyGraph S h_one h_symm).Reachable 1 (x ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      exact cayley_reachable_mul S h_one h_symm ih hx

theorem cayley_connected_of_forall_reachable {G : Type*} [Group G]
    (S : List G) (h_one : (1 : G) ∉ S) (h_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (h_all : ∀ g : G, (cayleyGraph S h_one h_symm).Reachable 1 g) :
    (cayleyGraph S h_one h_symm).Connected :=
  ⟨fun u v => (h_all u).symm.trans (h_all v)⟩

end Cayley

/-! ### Walk Step Extraction, Non-Backtracking Words, and Girth Certification -/

section GirthCert

/-- Extract the sequence of right-multiplication steps `u⁻¹ * x` along a walk in `cayleyGraph S`. -/
def walkSteps {G : Type*} [Group G] {S : List G} {h_one : (1 : G) ∉ S}
    {h_symm : ∀ s ∈ S, s⁻¹ ∈ S} {u v : G} :
    (cayleyGraph S h_one h_symm).Walk u v → List G
  | .nil => []
  | @SimpleGraph.Walk.cons _ _ u x _ _ q => (u⁻¹ * x) :: walkSteps q

/-- Reconstruct vertex support from a starting vertex `u` and a step list `L`. -/
def reconSupport {G : Type*} [Group G] : G → List G → List G
  | u, [] => [u]
  | u, s :: L => u :: reconSupport (u * s) L

/-- Reconstruct undirected edges from a starting vertex `u` and a step list `L`. -/
def reconEdges {G : Type*} [Group G] : G → List G → List (Sym2 G)
  | _, [] => []
  | u, s :: L => s(u, u * s) :: reconEdges (u * s) L

theorem support_eq_reconSupport {G : Type*} [Group G] {S : List G} {h_one : (1 : G) ∉ S}
    {h_symm : ∀ s ∈ S, s⁻¹ ∈ S} {u v : G}
    (p : (cayleyGraph S h_one h_symm).Walk u v) :
    p.support = reconSupport u (walkSteps p) := by
  induction p with
  | nil => rfl
  | @cons u x v _ q ih =>
      simp [SimpleGraph.Walk.support_cons, walkSteps, reconSupport, mul_inv_cancel_left, ih]

theorem walkSteps_length {G : Type*} [Group G] {S : List G} {h_one : (1 : G) ∉ S}
    {h_symm : ∀ s ∈ S, s⁻¹ ∈ S} {u v : G}
    (p : (cayleyGraph S h_one h_symm).Walk u v) :
    (walkSteps p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkSteps, ih]

theorem walkSteps_prod {G : Type*} [Group G] {S : List G} {h_one : (1 : G) ∉ S}
    {h_symm : ∀ s ∈ S, s⁻¹ ∈ S} {u v : G}
    (p : (cayleyGraph S h_one h_symm).Walk u v) :
    u * (walkSteps p).prod = v := by
  induction p with
  | nil => simp [walkSteps]
  | @cons u x v _ q ih =>
      calc
        u * (walkSteps (SimpleGraph.Walk.cons ‹_› q)).prod
            = u * ((u⁻¹ * x) * (walkSteps q).prod) := rfl
        _ = (u * (u⁻¹ * x)) * (walkSteps q).prod := (mul_assoc _ _ _).symm
        _ = x * (walkSteps q).prod := by rw [mul_inv_cancel_left]
        _ = v := ih

/-- Non-backtracking words of exact length `k` over `S`. -/
def nbWordsExact {G : Type*} [Group G] [DecidableEq G] (S : List G) : ℕ → List (List G)
  | 0 => [[]]
  | k + 1 =>
      (nbWordsExact S k).flatMap fun L =>
        (S.filter fun s =>
          match L with
          | [] => true
          | s₂ :: _ => s₂ != s⁻¹).map fun s => s :: L

/-- All non-backtracking words of length at most `d` over `S`. -/
def nbWordsUpTo {G : Type*} [Group G] [DecidableEq G] (S : List G) (d : ℕ) : List (List G) :=
  (List.range (d + 1)).flatMap (nbWordsExact S)

theorem walkSteps_mem_nbWordsExact {G : Type*} [Group G] [DecidableEq G]
    {S : List G} {h_one : (1 : G) ∉ S} {h_symm : ∀ s ∈ S, s⁻¹ ∈ S} {u v : G}
    (p : (cayleyGraph S h_one h_symm).Walk u v) (hp : p.IsPath) :
    walkSteps p ∈ nbWordsExact S p.length := by
  induction p with
  | nil => simp [walkSteps, nbWordsExact]
  | @cons u x v h q ih =>
      have hsup : (u :: q.support).Nodup := by
        simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup
      rw [List.nodup_cons] at hsup
      have hq : q.IsPath := SimpleGraph.Walk.IsPath.mk' hsup.2
      have ihq : walkSteps q ∈ nbWordsExact S q.length := ih hq
      simp only [SimpleGraph.Walk.length_cons, nbWordsExact, List.mem_flatMap, List.mem_map,
        List.mem_filter]
      refine ⟨walkSteps q, ihq, u⁻¹ * x, ⟨h, ?_⟩, rfl⟩
      cases q with
      | nil => rfl
      | @cons x z v _ q' =>
          simp only [walkSteps, bne_iff_ne, ne_eq]
          intro heq
          have hz : z = u := by
            have h1 : x * (x⁻¹ * z) = x * (u⁻¹ * x)⁻¹ := congrArg (x * ·) heq
            simpa [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using h1
          subst hz
          apply hsup.1
          simp [SimpleGraph.Walk.support_cons]

theorem walkSteps_mem_nbWordsUpTo {G : Type*} [Group G] [DecidableEq G]
    {S : List G} {h_one : (1 : G) ∉ S} {h_symm : ∀ s ∈ S, s⁻¹ ∈ S} {u v : G} {d : ℕ}
    (p : (cayleyGraph S h_one h_symm).Walk u v) (hp : p.IsPath) (hd : p.length ≤ d) :
    walkSteps p ∈ nbWordsUpTo S d := by
  unfold nbWordsUpTo
  rw [List.mem_flatMap]
  exact ⟨p.length, List.mem_range.mpr (Nat.lt_succ_of_le hd), walkSteps_mem_nbWordsExact p hp⟩

theorem injOn_of_nodup_map {α β : Type*} {l : List α} {g : α → β}
    (h : (l.map g).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : g x = g y) :
    x = y := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
      rw [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp hx with rfl | hx' <;>
        rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exfalso; exact h.1 (hxy ▸ List.mem_map_of_mem hy')
      · exfalso; exact h.1 (hxy.symm ▸ List.mem_map_of_mem hx')
      · exact ih h.2 hx' hy'

/-- Structurally recursive bounded-fuel merge of two natural-number lists using kernel `Nat.ble`. -/
def mergeNat : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      Bool.casesOn (Nat.ble x y)
        (y :: mergeNat fuel (x :: xs) ys)
        (x :: mergeNat fuel xs (y :: ys))

private theorem perm_cons_append (y : ℕ) :
    ∀ (l₁ l₂ : List ℕ), (y :: (l₁ ++ l₂)).Perm (l₁ ++ y :: l₂)
  | [], _ => List.Perm.refl _
  | x :: xs, l₂ =>
      (List.Perm.swap y x (xs ++ l₂)).symm.trans ((perm_cons_append y xs l₂).cons x)

theorem mergeNat_perm : ∀ (fuel : ℕ) (xs ys : List ℕ), (mergeNat fuel xs ys).Perm (xs ++ ys)
  | 0, _, _ => List.Perm.refl _
  | _ + 1, [], _ => by simp [mergeNat]
  | _ + 1, _ :: _, [] => by simp [mergeNat]
  | fuel + 1, x :: xs, y :: ys => by
      unfold mergeNat
      cases Nat.ble x y
      · exact ((mergeNat_perm fuel (x :: xs) ys).cons y).trans (perm_cons_append y (x :: xs) ys)
      · simpa [List.cons_append] using (mergeNat_perm fuel xs (y :: ys)).cons x

/-- Pairwise merge of adjacent runs using bounded-fuel structural `mergeNat` without length queries. -/
def mergePairs (mergeFuel : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeNat mergeFuel a b :: mergePairs mergeFuel rest

theorem mergePairs_flatten_perm (mergeFuel : ℕ) :
    ∀ (runs : List (List ℕ)), (mergePairs mergeFuel runs).flatten.Perm runs.flatten
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | a :: b :: rest => by
      simp only [mergePairs, List.flatten_cons]
      rw [← List.append_assoc]
      exact (mergeNat_perm mergeFuel a b).append (mergePairs_flatten_perm mergeFuel rest)

/-- Bottom-up tournament mergesort avoiding call-by-name list re-evaluation in WHNF. -/
def bottomUpSortAux (mergeFuel : ℕ) : ℕ → List (List ℕ) → List ℕ
  | 0, runs => runs.flatten
  | _ + 1, [] => []
  | _ + 1, [a] => a
  | rounds + 1, runs => bottomUpSortAux mergeFuel rounds (mergePairs mergeFuel runs)

theorem bottomUpSortAux_perm (mergeFuel : ℕ) :
    ∀ (rounds : ℕ) (runs : List (List ℕ)),
      (bottomUpSortAux mergeFuel rounds runs).Perm runs.flatten
  | 0, _ => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | _ + 1, [a] => by simp [bottomUpSortAux]
  | rounds + 1, a :: b :: rest =>
      (bottomUpSortAux_perm mergeFuel rounds (mergePairs mergeFuel (a :: b :: rest))).trans
        (mergePairs_flatten_perm mergeFuel (a :: b :: rest))

/-- Bottom-up bounded-fuel mergesort for pure-kernel WHNF evaluation. -/
def fuelMergeSort (rounds mergeFuel : ℕ) (xs : List ℕ) : List ℕ :=
  bottomUpSortAux mergeFuel rounds (xs.map fun x => [x])

private theorem flatten_map_singleton : ∀ (xs : List ℕ), (xs.map fun x => [x]).flatten = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (flatten_map_singleton xs)

theorem fuelMergeSort_perm (rounds mergeFuel : ℕ) (xs : List ℕ) :
    (fuelMergeSort rounds mergeFuel xs).Perm xs := by
  unfold fuelMergeSort
  have h := bottomUpSortAux_perm mergeFuel rounds (xs.map fun x => [x])
  rwa [flatten_map_singleton] at h

/-- Boolean check that a list of natural numbers is strictly increasing via kernel `Nat.ble`. -/
def isStrictlyIncBool : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
      Bool.casesOn (Nat.ble b a) (isStrictlyIncBool (b :: rest)) false

private theorem lt_and_tail_of_strictlyInc {a b : ℕ} {rest : List ℕ}
    (h : isStrictlyIncBool (a :: b :: rest) = true) :
    a < b ∧ isStrictlyIncBool (b :: rest) = true := by
  unfold isStrictlyIncBool at h
  cases hble : Nat.ble b a
  · rw [hble] at h
    have hnle : ¬ b ≤ a := by
      rw [← Nat.ble_eq]
      simp [hble]
    exact ⟨Nat.lt_of_not_le hnle, h⟩
  · rw [hble] at h
    cases h

private theorem lt_mem_of_strictlyInc :
    ∀ {a : ℕ} {l : List ℕ}, isStrictlyIncBool (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, hx => nomatch hx
  | _, _ :: _, h, _, hx => by
      have ⟨hlt, hrest⟩ := lt_and_tail_of_strictlyInc h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlt
      · exact lt_trans hlt (lt_mem_of_strictlyInc hrest _ hx')

theorem nodup_of_strictlyInc : ∀ {l : List ℕ}, isStrictlyIncBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
      have hall : ∀ x ∈ b :: rest, a < x := lt_mem_of_strictlyInc h
      have ⟨_, hrest⟩ := lt_and_tail_of_strictlyInc h
      exact List.nodup_cons.mpr ⟨fun ha => Nat.lt_irrefl a (hall a ha), nodup_of_strictlyInc hrest⟩

theorem nodup_of_fuelMergeSort (rounds mergeFuel : ℕ) (l : List ℕ)
    (h : isStrictlyIncBool (fuelMergeSort rounds mergeFuel l) = true) : l.Nodup :=
  (fuelMergeSort_perm rounds mergeFuel l).nodup_iff.mp (nodup_of_strictlyInc h)

/-- **Half-girth non-backtracking bridge theorem**: If all non-backtracking words of length at most
`d` over `S` map under `enc ∘ List.prod` to duplicate-free `ℕ` codes, then `cayleyGraph S` has
extended girth at least `2 * d + 1`. -/
theorem le_egirth_of_nbWords_nodup {G : Type*} [Group G] [DecidableEq G]
    (S : List G) (h_one : (1 : G) ∉ S) (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) (enc : G → ℕ) (d : ℕ)
    (h_nodup : ((nbWordsUpTo S d).map (fun L => enc L.prod)).Nodup) :
    ((2 * d + 1 : ℕ) : ℕ∞) ≤ (cayleyGraph S h_one h_symm).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  by_contra! hlt
  have hlen_le : w.length ≤ 2 * d := by
    have hlt' : (w.length : ℕ∞) < ((2 * d + 1 : ℕ) : ℕ∞) := hlt
    exact Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hlt')
  let iso := cayleyMulLeftIso S h_one h_symm a⁻¹
  let w_map := w.map iso.toHom
  have hw_map : w_map.IsCycle := hw.map iso.injective
  have ha : iso.toHom a = 1 := by
    change a⁻¹ * a = 1
    exact inv_mul_cancel a
  let w₀ : (cayleyGraph S h_one h_symm).Walk 1 1 := w_map.copy ha ha
  have hw₀ : w₀.IsCycle := (SimpleGraph.Walk.isCycle_copy w_map ha).mpr hw_map
  have hw₀_len : w₀.length = w.length := by
    simp [w₀, w_map]
  have h3 : 3 ≤ w₀.length := hw₀.three_le_length
  have h2d : w₀.length ≤ 2 * d := hw₀_len ▸ hlen_le
  let m : ℕ := w₀.length / 2
  have hm_pos : 0 < m := by omega
  have hm_lt : m < w₀.length := by omega
  have hm_le_d : m ≤ d := by omega
  have hrem_le_d : w₀.length - m ≤ d := by omega
  let p₁ := w₀.take m
  let p₂ := (w₀.drop m).reverse
  have hp₁_path : p₁.IsPath := hw₀.isPath_take hm_lt
  have hp₂_path : p₂.IsPath := (hw₀.isPath_drop hm_pos).reverse
  have hp₁_len : p₁.length ≤ d := by
    rw [SimpleGraph.Walk.take_length]
    exact le_trans (Nat.min_le_left _ _) hm_le_d
  have hp₂_len : p₂.length ≤ d := by
    rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.drop_length]
    exact hrem_le_d
  have hmem₁ : walkSteps p₁ ∈ nbWordsUpTo S d := walkSteps_mem_nbWordsUpTo p₁ hp₁_path hp₁_len
  have hmem₂ : walkSteps p₂ ∈ nbWordsUpTo S d := walkSteps_mem_nbWordsUpTo p₂ hp₂_path hp₂_len
  have hprod : (walkSteps p₁).prod = (walkSteps p₂).prod := by
    have h1 := walkSteps_prod p₁
    have h2 := walkSteps_prod p₂
    rw [one_mul] at h1 h2
    exact h1.trans h2.symm
  have hsteps_eq : walkSteps p₁ = walkSteps p₂ :=
    injOn_of_nodup_map h_nodup hmem₁ hmem₂ (congrArg enc hprod)
  have hsup_eq : p₁.support = p₂.support := by
    rw [support_eq_reconSupport p₁, support_eq_reconSupport p₂, hsteps_eq]
  have hp_eq : p₁ = p₂ := SimpleGraph.Walk.ext_support hsup_eq
  have hedges_eq : w₀.edges.take m = (w₀.edges.drop m).reverse := by
    simpa [p₁, p₂, SimpleGraph.Walk.edges_take, SimpleGraph.Walk.edges_reverse,
      SimpleGraph.Walk.edges_drop] using congrArg SimpleGraph.Walk.edges hp_eq
  have htake_len : (w₀.edges.take m).length = m := by
    rw [List.length_take, SimpleGraph.Walk.length_edges]
    omega
  cases htake : w₀.edges.take m with
  | nil =>
      rw [htake, List.length_nil] at htake_len
      omega
  | cons e es =>
      have he_take : e ∈ w₀.edges.take m := by simp [htake]
      have he_drop : e ∈ w₀.edges.drop m := by
        have he_rev : e ∈ (w₀.edges.drop m).reverse := by
          rw [← hedges_eq]
          exact he_take
        exact List.mem_reverse.mp he_rev
      have hnd_edges : (w₀.edges.take m ++ w₀.edges.drop m).Nodup := by
        rw [List.take_append_drop]
        exact hw₀.edges_nodup
      exact (List.nodup_append.mp hnd_edges).2.2 e he_take e he_drop rfl

/-- Construct a walk from `u` to `u * steps.prod` in `cayleyGraph S` from a valid step list. -/
def walkOfSteps {G : Type*} [Group G] (S : List G) (h_one : (1 : G) ∉ S)
    (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) :
    (u : G) → (steps : List G) → (∀ s ∈ steps, s ∈ S) →
      (cayleyGraph S h_one h_symm).Walk u (u * steps.prod)
  | u, [], _ => SimpleGraph.Walk.nil.copy rfl (mul_one u).symm
  | u, s :: L, hS =>
      have hs : s ∈ S := hS s List.mem_cons_self
      have hadj : (cayleyGraph S h_one h_symm).Adj u (u * s) := by
        change u⁻¹ * (u * s) ∈ S
        rwa [inv_mul_cancel_left]
      have hL : ∀ t ∈ L, t ∈ S := fun t ht => hS t (List.mem_cons_of_mem s ht)
      (SimpleGraph.Walk.cons hadj (walkOfSteps S h_one h_symm (u * s) L hL)).copy rfl
        (by simp [List.prod_cons, mul_assoc])

theorem walkOfSteps_length {G : Type*} [Group G] (S : List G) (h_one : (1 : G) ∉ S)
    (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) (u : G) (steps : List G) (hS : ∀ s ∈ steps, s ∈ S) :
    (walkOfSteps S h_one h_symm u steps hS).length = steps.length := by
  induction steps generalizing u with
  | nil => simp [walkOfSteps]
  | cons s L ih =>
      simp [walkOfSteps, ih (u * s)]

theorem walkOfSteps_support {G : Type*} [Group G] (S : List G) (h_one : (1 : G) ∉ S)
    (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) (u : G) (steps : List G) (hS : ∀ s ∈ steps, s ∈ S) :
    (walkOfSteps S h_one h_symm u steps hS).support = reconSupport u steps := by
  induction steps generalizing u with
  | nil => simp [walkOfSteps, reconSupport]
  | cons s L ih =>
      simp [walkOfSteps, reconSupport, ih (u * s)]

theorem walkOfSteps_edges {G : Type*} [Group G] (S : List G) (h_one : (1 : G) ∉ S)
    (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) (u : G) (steps : List G) (hS : ∀ s ∈ steps, s ∈ S) :
    (walkOfSteps S h_one h_symm u steps hS).edges = reconEdges u steps := by
  induction steps generalizing u with
  | nil => simp [walkOfSteps, reconEdges]
  | cons s L ih =>
      simp [walkOfSteps, reconEdges, ih (u * s)]

/-- Certify exact `egirth = g` and `girth = g` from `(g : ℕ∞) ≤ Γ.egirth` together with an explicit
closed cycle step list of length `g ≥ 3` whose `reconSupport` tail is duplicate-free. -/
theorem egirth_eq_and_girth_eq_of_cycleSteps {G : Type*} [Group G]
    (S : List G) (h_one : (1 : G) ∉ S) (h_symm : ∀ s ∈ S, s⁻¹ ∈ S) (g : ℕ) (hg3 : 3 ≤ g)
    (hle : (g : ℕ∞) ≤ (cayleyGraph S h_one h_symm).egirth)
    (steps : List G) (hS : ∀ s ∈ steps, s ∈ S) (hlen : steps.length = g)
    (hprod : steps.prod = 1)
    (htail : ((reconSupport (1 : G) steps).tail).Nodup) :
    (cayleyGraph S h_one h_symm).egirth = g ∧
      (cayleyGraph S h_one h_symm).girth = g := by
  have hend : (1 : G) * steps.prod = 1 := by rw [hprod, mul_one]
  let w : (cayleyGraph S h_one h_symm).Walk 1 1 :=
    (walkOfSteps S h_one h_symm 1 steps hS).copy rfl hend
  have hw_len : w.length = g := by
    rw [SimpleGraph.Walk.length_copy, walkOfSteps_length, hlen]
  have hw_sup : w.support = reconSupport (1 : G) steps := by
    rw [SimpleGraph.Walk.support_copy, walkOfSteps_support]
  have hw_not_nil : ¬ w.Nil := by
    intro hnil
    have : w.length = 0 := by simp [hnil.eq_nil]
    omega
  have hw_cyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, SimpleGraph.Walk.isPath_def]
    refine ⟨?_, hw_len ▸ hg3⟩
    rw [SimpleGraph.Walk.support_tail_of_not_nil w hw_not_nil, hw_sup]
    exact htail
  have hge : (cayleyGraph S h_one h_symm).egirth ≤ (g : ℕ∞) := by
    rw [← hw_len]
    exact hw_cyc.egirth_le_length
  have heg : (cayleyGraph S h_one h_symm).egirth = (g : ℕ∞) := le_antisymm hge hle
  refine ⟨heg, ?_⟩
  simp [SimpleGraph.girth, heg]


/-- Along any walk in a symmetric Cayley graph whose generators flip a boolean vertex parity `par`,
the endpoint parities match iff the walk has even length. -/
theorem walk_even_of_bipartite {G : Type*} [Group G] {S : List G} {h_one : (1 : G) ∉ S}
    {h_symm : ∀ s ∈ S, s⁻¹ ∈ S} (par : G → Bool)
    (h_step : ∀ (u : G), ∀ s ∈ S, par (u * s) = !par u) {u v : G}
    (p : (cayleyGraph S h_one h_symm).Walk u v) :
    (if p.length % 2 = 0 then par u else !par u) = par v := by
  induction p with
  | nil => simp
  | @cons u x _ h q ih =>
      have hx : par x = !par u := by
        have hmul : u * (u⁻¹ * x) = x := mul_inv_cancel_left u x
        rw [← hmul]
        exact h_step u (u⁻¹ * x) h
      rw [← ih, hx, SimpleGraph.Walk.length_cons]
      by_cases he : q.length % 2 = 0
      · have ho : (q.length + 1) % 2 ≠ 0 := by omega
        simp [he, ho]
      · have ho : (q.length + 1) % 2 = 0 := by omega
        simp [he, ho]

/-- **Bipartite even-girth non-backtracking bridge theorem**: If `cayleyGraph S` admits a boolean
bipartition `par` flipped by right-multiplication by every `s ∈ S`, and all non-backtracking words
of length at most `d` over `S` map under `enc ∘ List.prod` to duplicate-free `ℕ` codes, then
`cayleyGraph S` has extended girth at least `2 * d + 2`. -/
theorem le_egirth_even_of_bipartite_nbWords_nodup {G : Type*} [Group G] [DecidableEq G]
    (S : List G) (h_one : (1 : G) ∉ S) (h_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (par : G → Bool) (h_step : ∀ (u : G), ∀ s ∈ S, par (u * s) = !par u)
    (enc : G → ℕ) (d : ℕ)
    (h_nodup : ((nbWordsUpTo S d).map (fun L => enc L.prod)).Nodup) :
    ((2 * d + 2 : ℕ) : ℕ∞) ≤ (cayleyGraph S h_one h_symm).egirth := by
  have hodd : ((2 * d + 1 : ℕ) : ℕ∞) ≤ (cayleyGraph S h_one h_symm).egirth :=
    le_egirth_of_nbWords_nodup S h_one h_symm enc d h_nodup
  rw [SimpleGraph.le_egirth] at hodd ⊢
  intro a w hw
  by_contra! hlt
  have hlt_nat : w.length < 2 * d + 2 := ENat.natCast_lt_natCast.mp hlt
  have hnot_odd : ¬ (w.length : ℕ∞) < ((2 * d + 1 : ℕ) : ℕ∞) := not_lt.mpr (hodd a w hw)
  have hge_nat : 2 * d + 1 ≤ w.length :=
    not_lt.mp fun h => hnot_odd (ENat.natCast_lt_natCast.mpr h)
  have hev_eq := walk_even_of_bipartite par h_step w
  have hev : w.length % 2 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte] at hev_eq
    cases par a <;> simp at hev_eq
  omega

end GirthCert

end TruthMines.CageUpperBounds
