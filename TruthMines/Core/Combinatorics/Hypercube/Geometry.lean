module

public import TruthMines.Core.Combinatorics.Hypercube.Subcube
public import TruthMines.Core.Verification.HypercubeMaskSoundness
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Hypercube graph masks, subcube incidence, and automorphisms

The native graph-to-mask correspondence for dimensions two through four uses the
same ordered edge tables as the pure kernel evaluator. Exact facet/face/edge
embeddings, extension masks, and automorphism actions are independent of the
particular forbidden cycle and of any numerical flag certificate.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Combinatorics.Hypercube

open TruthMines.Core.Verification.HypercubeMask

/-! ## Vertex & Edge Mask Encodings on `QVert d` -/

/-- Decode a natural number `x < 2 ^ d` into a hypercube vertex `QVert d` (LSB = coordinate `0`). -/
def natToVert (d x : ℕ) : QVert d :=
  fun i => decide ((x / 2 ^ i.1) % 2 = 1)

/-- Encode a hypercube vertex `v : QVert d` into a natural number `< 2 ^ d`. -/
def vertToNat {d : ℕ} (v : QVert d) : ℕ :=
  ∑ i : Fin d, if v i then 2 ^ i.1 else 0

lemma vertToNat_lt {d : ℕ} (v : QVert d) : vertToNat v < 2 ^ d := by
  have h : vertToNat v = ∑ i : Fin d, (if v i then 1 else 0) * 2 ^ i.1 := by
    unfold vertToNat
    refine Finset.sum_congr rfl fun i _ => by cases v i <;> simp
  rw [h]
  exact sum_bit_mul_pow_lt d (fun i => if v i then 1 else 0) (fun i => by cases v i <;> decide)

lemma natToVert_vertToNat {d : ℕ} (v : QVert d) : natToVert d (vertToNat v) = v := by
  ext i
  have h : vertToNat v = ∑ j : Fin d, (if v j then 1 else 0) * 2 ^ j.1 := by
    unfold vertToNat
    refine Finset.sum_congr rfl fun j _ => by cases v j <;> simp
  have hb := sum_bit_mul_pow_eq_bit d (fun j => if v j then 1 else 0)
    (fun j => by cases v j <;> decide) i.1
  rw [dite_eq_left i.2, bit_eq] at hb
  unfold natToVert
  rw [h, hb]
  cases v i <;> decide

lemma vertToNat_natToVert {d x : ℕ} (hx : x < 2 ^ d) : vertToNat (natToVert d x) = x := by
  have hgo : ∀ (n y : ℕ), y < 2 ^ n →
      (∑ i : Fin n, if decide ((y / 2 ^ i.1) % 2 = 1) then 2 ^ i.1 else 0) = y := by
    intro n
    induction n with
    | zero => intro y hy; simp; omega
    | succ n ih =>
      intro y hy
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ]
      have hshift :
          (∑ i : Fin n, if decide ((y / 2 ^ (i.1 + 1)) % 2 = 1) then 2 ^ (i.1 + 1) else 0) =
          2 * ∑ i : Fin n, if decide (((y / 2) / 2 ^ i.1) % 2 = 1) then 2 ^ i.1 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        split_ifs <;> ring
      rw [hshift, ih (y / 2) (by rw [pow_succ'] at hy; omega)]
      have hrem : (if decide (y % 2 = 1) = true then 1 else 0) = y % 2 := by
        by_cases h1 : y % 2 = 1
        · simp [h1]
        · simp [h1]; omega
      omega
  exact hgo d x hx

lemma natToVert_inj {d x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d)
    (h : natToVert d x = natToVert d y) : x = y := by
  have := congrArg vertToNat h
  rwa [vertToNat_natToVert hx, vertToNat_natToVert hy] at this

/-- Canonical edge list of `Q₂` (`4` edges). -/
def q2Edges : List (ℕ × ℕ) :=
  [(0, 1), (2, 3), (0, 2), (1, 3)]

/-- Canonical edge list of `Q₄` (`32` edges: axes 0, 1, 2, 3 in order). -/
def q4Edges : List (ℕ × ℕ) :=
  [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15),
   (0, 2), (1, 3), (4, 6), (5, 7), (8, 10), (9, 11), (12, 14), (13, 15),
   (0, 4), (1, 5), (2, 6), (3, 7), (8, 12), (9, 13), (10, 14), (11, 15),
   (0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15)]

/-- Bitmask of edges of `K` along an explicit vertex-pair list `es`. -/
def graphMaskOfEdges {d : ℕ} (K : SimpleGraph (QVert d)) [DecidableRel K.Adj]
    (es : List (ℕ × ℕ)) : ℕ :=
  ∑ i : Fin es.length,
    if K.Adj (natToVert d (es.getD i.1 (0, 0)).1) (natToVert d (es.getD i.1 (0, 0)).2)
    then 2 ^ i.1 else 0

lemma graphMaskOfEdges_lt {d : ℕ} (K : SimpleGraph (QVert d)) [DecidableRel K.Adj]
    (es : List (ℕ × ℕ)) : graphMaskOfEdges K es < 2 ^ es.length := by
  have h : graphMaskOfEdges K es =
      ∑ i : Fin es.length,
        (if K.Adj (natToVert d (es.getD i.1 (0, 0)).1) (natToVert d (es.getD i.1 (0, 0)).2)
         then 1 else 0) * 2 ^ i.1 := by
    unfold graphMaskOfEdges
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [h]
  exact sum_bit_mul_pow_lt es.length _ (fun i => by split_ifs <;> decide)

lemma bit_graphMaskOfEdges {d : ℕ} (K : SimpleGraph (QVert d)) [DecidableRel K.Adj]
    (es : List (ℕ × ℕ)) (k : ℕ) :
    bit (graphMaskOfEdges K es) k =
      if k < es.length then
        if K.Adj (natToVert d (es.getD k (0, 0)).1) (natToVert d (es.getD k (0, 0)).2)
        then 1 else 0
      else 0 := by
  have h : graphMaskOfEdges K es =
      ∑ i : Fin es.length,
        (if K.Adj (natToVert d (es.getD i.1 (0, 0)).1) (natToVert d (es.getD i.1 (0, 0)).2)
         then 1 else 0) * 2 ^ i.1 := by
    unfold graphMaskOfEdges
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [h, sum_bit_mul_pow_eq_bit es.length _ (fun i => by split_ifs <;> decide) k]
  split_ifs <;> rfl

/-- Canonical 4-bit `Q₂`, 12-bit `Q₃`, and 32-bit `Q₄` edge masks. -/
def q2Mask (K : SimpleGraph (QVert 2)) [DecidableRel K.Adj] : ℕ := graphMaskOfEdges K q2Edges
def q3Mask (K : SimpleGraph (QVert 3)) [DecidableRel K.Adj] : ℕ := graphMaskOfEdges K q3Edges
def q4Mask (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] : ℕ := graphMaskOfEdges K q4Edges

lemma q2Mask_lt (K : SimpleGraph (QVert 2)) [DecidableRel K.Adj] : q2Mask K < 16 :=
  graphMaskOfEdges_lt K q2Edges

lemma q3Mask_lt (K : SimpleGraph (QVert 3)) [DecidableRel K.Adj] : q3Mask K < 4096 :=
  graphMaskOfEdges_lt K q3Edges

/-- Two natural numbers `< 2 ^ n` with identical bits `0..n-1` are equal. -/
lemma eq_of_bit_eq {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ k < n, bit x k = bit y k) : x = y := by
  have hx' := vertToNat_natToVert hx
  have hy' := vertToNat_natToVert hy
  rw [← hx', ← hy']
  congr 1
  ext i
  unfold natToVert
  have hbi := h i.1 i.2
  rw [bit_eq, bit_eq] at hbi
  rw [hbi]

/-! ## Canonical Subcube Embeddings inside `Q₃` and `Q₄` -/

/-- Delete axis `df` from `Fin 4` in increasing order. -/
def rem3Of4 (df : Fin 4) : Fin 3 ↪ Fin 4 :=
  ⟨fun i => if i.1 < df.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩, by
    intro a b hab
    dsimp only at hab
    split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp only at this; exact Fin.ext (by omega))⟩

lemma rem3Of4_val (df : Fin 4) (i : Fin 3) :
    (rem3Of4 df i).1 = if i.1 < df.1 then i.1 else i.1 + 1 := by
  change (if i.1 < df.1 then (⟨i.1, by omega⟩ : Fin 4) else ⟨i.1 + 1, by omega⟩).1 = _
  split_ifs <;> rfl

/-- The `f`-th `Q₃`-facet (`f = 2 * df + b`) of `Q₄` as an `OrientedSubcube 3 4`. -/
def facetSubcube (f : Fin 8) : OrientedSubcube 3 4 where
  dirs := rem3Of4 ⟨f.1 / 2, by omega⟩
  base := fun j => decide (j.1 = f.1 / 2 ∧ f.1 % 2 = 1)
  base_false := by
    intro i
    change decide ((rem3Of4 ⟨f.1 / 2, by omega⟩ i).1 = f.1 / 2 ∧ f.1 % 2 = 1) = false
    rw [rem3Of4_val]
    dsimp only
    split_ifs <;> simp <;> omega

/-- Check that `facetSubcube f` maps `q3Edges[k]` to `q4Edges[q4FacetEdges[f][k]]` (as unordered pairs). -/
private lemma facetSubcube_edges_match (f : Fin 8) (k : Fin 12) :
    let e3 := q3Edges.getD k.1 (0, 0)
    let u := vertToNat ((facetSubcube f).vertex (natToVert 3 e3.1))
    let v := vertToNat ((facetSubcube f).vertex (natToVert 3 e3.2))
    let e4 := q4Edges.getD ((q4FacetEdges.getD f.1 []).getD k.1 0) (0, 0)
    (u = e4.1 ∧ v = e4.2) ∨ (u = e4.2 ∧ v = e4.1) := by
  -- Note: `(facetSubcube f).vertex` uses `Classical.choose`, so compute explicitly via `base/dirs`!
  have hvert : ∀ (x : QVert 3),
      (facetSubcube f).vertex x = fun j : Fin 4 =>
        if h : j.1 = f.1 / 2 then decide (f.1 % 2 = 1)
        else if hlt : j.1 < f.1 / 2 then x ⟨j.1, by omega⟩
        else x ⟨j.1 - 1, by omega⟩ := by
    intro x
    ext j
    by_cases hj : j.1 = f.1 / 2
    · rw [dite_eq_left hj]
      rw [(facetSubcube f).vertex_other x (by
        intro i hi
        have hv := congrArg Fin.val hi
        change (rem3Of4 ⟨f.1 / 2, by omega⟩ i).1 = j.1 at hv
        rw [rem3Of4_val] at hv
        dsimp only at hv
        split_ifs at hv <;> omega)]
      simp [facetSubcube, hj]
    · rw [dite_eq_right hj]
      by_cases hlt : j.1 < f.1 / 2
      · rw [dite_eq_left hlt]
        have heq : (facetSubcube f).dirs ⟨j.1, by omega⟩ = j := by
          apply Fin.ext
          change (rem3Of4 ⟨f.1 / 2, by omega⟩ ⟨j.1, by omega⟩).1 = j.1
          rw [rem3Of4_val]; dsimp only; rw [ite_eq_left hlt]
        conv_lhs => rw [← heq]
        rw [(facetSubcube f).vertex_dirs]
      · rw [dite_eq_right hlt]
        have heq : (facetSubcube f).dirs ⟨j.1 - 1, by omega⟩ = j := by
          apply Fin.ext
          change (rem3Of4 ⟨f.1 / 2, by omega⟩ ⟨j.1 - 1, by omega⟩).1 = j.1
          rw [rem3Of4_val]; dsimp only; rw [ite_eq_right (by omega)]; omega
        conv_lhs => rw [← heq]
        rw [(facetSubcube f).vertex_dirs]
  dsimp only
  rw [hvert, hvert]
  fin_cases f <;> fin_cases k <;> decide

/-- `facetMask (q4Mask K) f` equals `q3Mask ((facetSubcube f).pullback K)` for every `f : Fin 8`. -/
theorem facetMask_q4Mask_eq (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] (f : Fin 8) :
    facetMask (q4Mask K) f = q3Mask ((facetSubcube f).pullback K) := by
  refine eq_of_bit_eq (facetMask_lt _ f) (show q3Mask ((facetSubcube f).pullback K) < 2 ^ 12 from q3Mask_lt _) fun k hk => ?_
  have hlen : (q4FacetEdges.getD f.1 []).length = 12 := by fin_cases f <;> decide
  have he4_lt : (q4FacetEdges.getD f.1 []).getD k 0 < 32 := by
    have hk' : k < 12 := hk
    generalize hf' : f = f0
    fin_cases f0 <;> interval_cases k <;> decide
  rw [facetMask, bit_extractMask, ite_eq_left (by omega), q4Mask, bit_graphMaskOfEdges,
    ite_eq_left (show _ < q4Edges.length from he4_lt), q3Mask, bit_graphMaskOfEdges,
    ite_eq_left (show k < q3Edges.length from hk)]
  have hm := facetSubcube_edges_match f ⟨k, hk⟩
  dsimp only at hm
  set e3 := q3Edges.getD k (0, 0)
  set e4 := q4Edges.getD ((q4FacetEdges.getD f.1 []).getD k 0) (0, 0)
  have hu_eq : (facetSubcube f).vertex (natToVert 3 e3.1) =
      natToVert 4 (vertToNat ((facetSubcube f).vertex (natToVert 3 e3.1))) :=
    (natToVert_vertToNat _).symm
  have hv_eq : (facetSubcube f).vertex (natToVert 3 e3.2) =
      natToVert 4 (vertToNat ((facetSubcube f).vertex (natToVert 3 e3.2))) :=
    (natToVert_vertToNat _).symm
  change (if K.Adj (natToVert 4 e4.1) (natToVert 4 e4.2) then 1 else 0) =
    if K.Adj ((facetSubcube f).vertex (natToVert 3 e3.1)) ((facetSubcube f).vertex (natToVert 3 e3.2))
    then 1 else 0
  rw [hu_eq, hv_eq]
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    by_cases hadj : K.Adj (natToVert 4 e4.1) (natToVert 4 e4.2)
    · rw [ite_eq_left hadj, ite_eq_left (K.adj_symm hadj)]
    · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj (K.adj_symm h))]

/-! ## Edge Count, `Q₂`-Extension, and `Q₁`-Extension Coordinate Identities -/

private lemma q4Edges_flip_match :
    ∀ i : Fin 32,
      vertToNat (flipCoord (natToVert 4 (q4Edges.getD i.1 (0, 0)).1) ⟨i.1 / 8, by omega⟩) =
        (q4Edges.getD i.1 (0, 0)).2 ∧
      (q4Edges.getD i.1 (0, 0)).2 < 16 := by
  decide

private lemma q4Edges_dir_fst_inj :
    ∀ a b : Fin 32,
      a.1 / 8 = b.1 / 8 →
      (q4Edges.getD a.1 (0, 0)).1 = (q4Edges.getD b.1 (0, 0)).1 →
      a = b := by
  decide

lemma ite_adj_symm {V : Type*} (G : SimpleGraph V) (a b : V)
    [Decidable (G.Adj a b)] [Decidable (G.Adj b a)] :
    (if G.Adj a b then (1 : ℕ) else 0) = if G.Adj b a then 1 else 0 := by
  by_cases h : G.Adj a b
  · rw [ite_eq_left h, ite_eq_left (G.adj_symm h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (G.adj_symm h'))]

/-- Exact edge count of `K ≤ hypercubeGraph 4` equals `popcountN 32 (q4Mask K)`. -/
theorem popcount_q4Mask_eq_edgeCount {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    (hK : K ≤ hypercubeGraph 4) :
    popcountN 32 (q4Mask K) = edgeCount K := by
  rw [edgeCount_eq_card_oriented1 hK, popcountN_eq_sum_bit]
  -- Bijection between `Fin 32` and `OrientedSubcube 1 4`: edge `i = (u, v)` has `u = base`, `v = flip u dir`
  let edgeToSub1 : Fin 32 → OrientedSubcube 1 4 := fun i =>
    let e := q4Edges.getD i.1 (0, 0)
    let dir : Fin 4 := ⟨i.1 / 8, by omega⟩
    { dirs := ⟨fun _ => dir, fun a b _ => Subsingleton.elim a b⟩
      base := natToVert 4 e.1
      base_false := fun _ => by
        change natToVert 4 (q4Edges.getD i.1 (0, 0)).1 ⟨i.1 / 8, _⟩ = false
        have h : ∀ j : Fin 32, natToVert 4 (q4Edges.getD j.1 (0, 0)).1 ⟨j.1 / 8, by omega⟩ = false := by decide
        exact h i }
  have hflip : ∀ i : Fin 32,
      flipCoord (edgeToSub1 i).base ((edgeToSub1 i).dirs 0) =
        natToVert 4 (q4Edges.getD i.1 (0, 0)).2 := by
    intro i
    apply (natToVert_vertToNat _).symm.trans
    change natToVert 4 (vertToNat (flipCoord (natToVert 4 (q4Edges.getD i.1 (0, 0)).1) ⟨i.1 / 8, by omega⟩)) = _
    rw [(q4Edges_flip_match i).1]
  have hinj : Function.Injective edgeToSub1 := by
    intro a b hab
    have hd : (edgeToSub1 a).dirs 0 = (edgeToSub1 b).dirs 0 := congrArg (fun E => E.dirs 0) hab
    have hb : (edgeToSub1 a).base = (edgeToSub1 b).base := congrArg OrientedSubcube.base hab
    have hbv : vertToNat (edgeToSub1 a).base = vertToNat (edgeToSub1 b).base := congrArg vertToNat hb
    have hlt16 : ∀ j : Fin 32, (q4Edges.getD j.1 (0, 0)).1 < 16 := by decide
    have h1 : a.1 / 8 = b.1 / 8 := congrArg Fin.val hd
    have h2 : (q4Edges.getD a.1 (0, 0)).1 = (q4Edges.getD b.1 (0, 0)).1 := by
      have ha : vertToNat (edgeToSub1 a).base = (q4Edges.getD a.1 (0, 0)).1 :=
        vertToNat_natToVert (hlt16 a)
      have hbb : vertToNat (edgeToSub1 b).base = (q4Edges.getD b.1 (0, 0)).1 :=
        vertToNat_natToVert (hlt16 b)
      rw [← ha, ← hbb, hbv]
    exact q4Edges_dir_fst_inj a b h1 h2
  have hcard : Fintype.card (OrientedSubcube 1 4) = 32 := by
    rw [card_orientedSubcube]; decide
  have hbij : Function.Bijective edgeToSub1 :=
    (Fintype.bijective_iff_injective_and_card edgeToSub1).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  let eqv : Fin 32 ≃ OrientedSubcube 1 4 := Equiv.ofBijective edgeToSub1 hbij
  rw [Finset.card_filter]
  refine Fintype.sum_equiv eqv _ _ fun i => ?_
  rw [q4Mask, bit_graphMaskOfEdges, ite_eq_left (show i.1 < q4Edges.length from i.2)]
  dsimp only [eqv]
  rw [Equiv.ofBijective_apply, hflip i]

/-- Summing `popcountN 12` over the 8 facets of `Q₄` counts every edge of `Q₄` exactly 3 times. -/
theorem sum_facet_popcount_eq_three (m4 : ℕ) :
    ∑ f : Fin 8, popcountN 12 (facetMask m4 f) = 3 * popcountN 32 m4 := by
  have hmult : ∀ e : Fin 32,
      (∑ f : Fin 8, if e.1 ∈ q4FacetEdges.getD f.1 [] then (1 : ℕ) else 0) = 3 := by
    intro e
    fin_cases e <;> decide
  have hnodup : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).Nodup := by
    intro f; fin_cases f <;> decide
  have hlen : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := by
    intro f; fin_cases f <;> decide
  have hlt32 : ∀ f : Fin 8, ∀ k : Fin 12, (q4FacetEdges.getD f.1 []).getD k.1 0 < 32 := by
    intro f k; fin_cases f <;> fin_cases k <;> decide
  have hfacet_sum' : ∀ f : Fin 8,
      popcountN 12 (facetMask m4 f) =
        ∑ e : Fin 32, if e.1 ∈ q4FacetEdges.getD f.1 [] then bit m4 e.1 else 0 := by
    intro f
    set xs := q4FacetEdges.getD f.1 []
    have hxs_len : xs.length = 12 := hlen f
    have hxs_nd : xs.Nodup := hnodup f
    rw [popcountN_eq_sum_bit, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => ⟨xs.getD k.1 0, hlt32 f k⟩) ?_ ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      have hk : k.1 < xs.length := by rw [hxs_len]; exact k.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact List.getElem_mem hk
    · intro a _ b _ hab
      have hval : xs.getD a.1 0 = xs.getD b.1 0 := congrArg Fin.val hab
      have ha : a.1 < xs.length := by rw [hxs_len]; exact a.2
      have hb : b.1 < xs.length := by rw [hxs_len]; exact b.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at hval
      exact Fin.ext ((List.Nodup.getElem_inj_iff hxs_nd).mp hval)
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp he.2
      refine ⟨⟨i, hxs_len ▸ hi⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hget
    · intro k _
      unfold facetMask
      rw [bit_extractMask, ite_eq_left (by rw [hxs_len]; exact k.2)]
  simp_rw [hfacet_sum']
  rw [Finset.sum_comm, popcountN_eq_sum_bit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : (∑ f : Fin 8, if e.1 ∈ q4FacetEdges.getD f.1 [] then bit m4 e.1 else 0) =
      (∑ f : Fin 8, if e.1 ∈ q4FacetEdges.getD f.1 [] then (1 : ℕ) else 0) * bit m4 e.1 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
  rw [h1, hmult e]

/-! ## `Q₂ → Q₃` Extension Mask and `Q₁ → Q₂` Extension Mask in Arbitrary `Qₙ` -/

/-- Extend an oriented `Q₂` subcube `E2` in `Qₙ` along direction `c` into a `Q₃` vertex map
(`x 2 = false` gives `E2`, `x 2 = true` flips coordinate `c`). -/
noncomputable def extendQ2ToQ3 {n : ℕ} (E2 : OrientedSubcube 2 n) (c : Fin n) (x : QVert 3) :
    QVert n :=
  let v := E2.vertex (fun i => x ⟨i.1, by omega⟩)
  if x 2 then flipCoord v c else v

/-- The 8-bit `Q₂ → Q₃` extension mask of `G` on oriented `Q₂` subcube `E2` along direction `c`. -/
noncomputable def extQ2Mask {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (c : Fin n) : ℕ :=
  ∑ k : Fin 8,
    let e := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    if G.Adj (extendQ2ToQ3 E2 c (natToVert 3 e.1)) (extendQ2ToQ3 E2 c (natToVert 3 e.2))
    then 2 ^ k.1 else 0

lemma extQ2Mask_lt {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (c : Fin n) : extQ2Mask G E2 c < 256 := by
  have h : extQ2Mask G E2 c =
      ∑ k : Fin 8,
        (let e := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
         if G.Adj (extendQ2ToQ3 E2 c (natToVert 3 e.1)) (extendQ2ToQ3 E2 c (natToVert 3 e.2))
         then 1 else 0) * 2 ^ k.1 := by
    unfold extQ2Mask
    refine Finset.sum_congr rfl fun k _ => by dsimp only; split_ifs <;> simp
  rw [h]
  exact sum_bit_mul_pow_lt 8 _ (fun k => by dsimp only; split_ifs <;> decide)

lemma bit_extQ2Mask {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (c : Fin n) (k : Fin 8) :
    let e := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    bit (extQ2Mask G E2 c) k.1 =
      if G.Adj (extendQ2ToQ3 E2 c (natToVert 3 e.1)) (extendQ2ToQ3 E2 c (natToVert 3 e.2))
      then 1 else 0 := by
  have h : extQ2Mask G E2 c =
      ∑ i : Fin 8,
        (let e := q3Edges.getD (extInQ3.getD i.1 0) (0, 0)
         if G.Adj (extendQ2ToQ3 E2 c (natToVert 3 e.1)) (extendQ2ToQ3 E2 c (natToVert 3 e.2))
         then 1 else 0) * 2 ^ i.1 := by
    unfold extQ2Mask
    refine Finset.sum_congr rfl fun i _ => by dsimp only; split_ifs <;> simp
  rw [h, sum_bit_mul_pow_eq_bit 8 _ (fun i => by dsimp only; split_ifs <;> decide) k.1, dite_eq_left k.2]

/-- Base bit (`0` or `1`) of an oriented `Q₁` subcube `E1` in `G`. -/
def q1Bit {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E1 : OrientedSubcube 1 n) : ℕ :=
  if G.Adj E1.base (flipCoord E1.base (E1.dirs 0)) then 1 else 0

lemma q1Bit_lt {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E1 : OrientedSubcube 1 n) : q1Bit G E1 < 2 := by
  unfold q1Bit; split_ifs <;> decide

/-- The 3-bit `Q₁ → Q₂` extension mask of `G` on oriented `Q₁` subcube `E1` along direction `c`. -/
def extQ1Mask {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E1 : OrientedSubcube 1 n) (c : Fin n) : ℕ :=
  let u := E1.base
  let v := flipCoord u (E1.dirs 0)
  (if G.Adj u (flipCoord u c) then 1 else 0) +
  (if G.Adj v (flipCoord v c) then 2 else 0) +
  (if G.Adj (flipCoord u c) (flipCoord v c) then 4 else 0)

lemma extQ1Mask_lt {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E1 : OrientedSubcube 1 n) (c : Fin n) : extQ1Mask G E1 c < 8 := by
  unfold extQ1Mask; dsimp only; split_ifs <;> omega

/-! ## Exact `Q₂`-Face and `Q₁`-Pair Coordinate Identities on `Q₄` and `Q₃` -/

/-- The 6 pairs `(d1, d2)` with `d1 < d2` in `Fin 4`, matching `pairings24` order. -/
def fixedAxisPairs4 : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The remaining two active axes `(r0, r1)` (`r0 < r1`) complementary to `fixedAxisPairs4[k]`. -/
def activeAxisPairs4 : List (Fin 4 × Fin 4) :=
  [(2, 3), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1)]

private lemma activeAxisPairs4_ne_fin (idx : Fin 24) :
    (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 ≠ (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 := by
  revert idx; decide

lemma face2Subcube4_base_false_aux :
    ∀ (idx : Fin 24) (i : Fin 2),
      let pairIdx := idx.1 / 4
      let b1 := decide ((idx.1 / 2) % 2 = 1)
      let b2 := decide (idx.1 % 2 = 1)
      let fx := fixedAxisPairs4.getD pairIdx (0, 1)
      let ac := activeAxisPairs4.getD pairIdx (2, 3)
      let j := if i.1 = 0 then ac.1 else ac.2
      (if j = fx.1 then b1 else if j = fx.2 then b2 else false) = false := by
  decide

/-- The `idx`-th canonically oriented `Q₂`-face of `Q₄` (`idx : Fin 24`, matching `pairings24`). -/
def face2Subcube4 (idx : Fin 24) : OrientedSubcube 2 4 :=
  let pairIdx := idx.1 / 4
  let b1 := decide ((idx.1 / 2) % 2 = 1)
  let b2 := decide (idx.1 % 2 = 1)
  let fx := fixedAxisPairs4.getD pairIdx (0, 1)
  let ac := activeAxisPairs4.getD pairIdx (2, 3)
  { dirs := ⟨fun i => if i.1 = 0 then ac.1 else ac.2, by
      intro a b hab
      have hne := activeAxisPairs4_ne_fin idx
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · rfl⟩
    base := fun j => if j = fx.1 then b1 else if j = fx.2 then b2 else false
    base_false := fun i => face2Subcube4_base_false_aux idx i }

/-- The two perpendicular directions `(d1, d2)` (`d1 < d2`) of `face2Subcube4 idx`. -/
def face2FixedDirs (idx : Fin 24) : Fin 4 × Fin 4 :=
  fixedAxisPairs4.getD (idx.1 / 4) (0, 1)

/-- Explicit vertex formula for `face2Subcube4 idx` (avoids `Classical.choose` in `decide`). -/
def face2Vertex4 (idx : Fin 24) (x : QVert 2) : QVert 4 :=
  let pairIdx := idx.1 / 4
  let b1 := decide ((idx.1 / 2) % 2 = 1)
  let b2 := decide (idx.1 % 2 = 1)
  let fx := fixedAxisPairs4.getD pairIdx (0, 1)
  let ac := activeAxisPairs4.getD pairIdx (2, 3)
  fun j => if j = ac.1 then x 0 else if j = ac.2 then x 1 else if j = fx.1 then b1 else b2

lemma face2Subcube4_vertex_eq (idx : Fin 24) (x : QVert 2) :
    (face2Subcube4 idx).vertex x = face2Vertex4 idx x := by
  ext j
  have hdisj :
      let ac := activeAxisPairs4.getD (idx.1 / 4) (2, 3)
      let fx := fixedAxisPairs4.getD (idx.1 / 4) (0, 1)
      ac.1 ≠ ac.2 ∧ fx.1 ≠ ac.1 ∧ fx.1 ≠ ac.2 ∧ fx.2 ≠ ac.1 ∧ fx.2 ≠ ac.2 ∧ fx.1 ≠ fx.2 := by
    revert idx; decide
  have hcov : j = (face2Subcube4 idx).dirs 0 ∨ j = (face2Subcube4 idx).dirs 1 ∨
      j = (face2FixedDirs idx).1 ∨ j = (face2FixedDirs idx).2 := by
    revert idx j; decide
  have hd0 : (face2Subcube4 idx).dirs 0 = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 := rfl
  have hd1 : (face2Subcube4 idx).dirs 1 = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 := rfl
  dsimp only at hdisj
  rcases hcov with rfl | rfl | rfl | rfl
  · rw [(face2Subcube4 idx).vertex_dirs, hd0]
    dsimp only [face2Vertex4]
    simp only [↓reduceIte]
  · rw [(face2Subcube4 idx).vertex_dirs, hd1]
    dsimp only [face2Vertex4]
    simp only [hdisj.1.symm, ↓reduceIte]
  · rw [(face2Subcube4 idx).vertex_other x (by
      intro i; fin_cases i
      · exact hdisj.2.1.symm
      · exact hdisj.2.2.1.symm)]
    dsimp only [face2Vertex4, face2Subcube4, face2FixedDirs]
    simp only [hdisj.2.1, hdisj.2.2.1, ↓reduceIte]
  · rw [(face2Subcube4 idx).vertex_other x (by
      intro i; fin_cases i
      · exact hdisj.2.2.2.1.symm
      · exact hdisj.2.2.2.2.1.symm)]
    dsimp only [face2Vertex4, face2Subcube4, face2FixedDirs]
    simp only [hdisj.2.2.2.1, hdisj.2.2.2.2.1, hdisj.2.2.2.2.2.symm, ↓reduceIte]

/-- Explicit `extendQ2ToQ3` vertex formula for `face2Subcube4 idx`. -/
def face2ExtVertex4 (idx : Fin 24) (c : Fin 4) (x : QVert 3) : QVert 4 :=
  let v := face2Vertex4 idx (fun i => x ⟨i.1, by omega⟩)
  if x 2 then flipCoord v c else v

lemma extendQ2ToQ3_face2_eq (idx : Fin 24) (c : Fin 4) (x : QVert 3) :
    extendQ2ToQ3 (face2Subcube4 idx) c x = face2ExtVertex4 idx c x := by
  simp [extendQ2ToQ3, face2ExtVertex4, face2Subcube4_vertex_eq]

/-- Check `q2Mask` and `extQ2Mask` on `face2Subcube4 idx` match `pairings24[idx]` bit-for-bit. -/
lemma pairings24_face2_q2_match (idx : Fin 24) (k : Fin 4) :
    let p := pairings24.getD idx.1 (0, 0, 0, 0)
    let e2 := q2Edges.getD k.1 (0, 0)
    let u := vertToNat (face2Vertex4 idx (natToVert 2 e2.1))
    let v := vertToNat (face2Vertex4 idx (natToVert 2 e2.2))
    let eA_idx := (q4FacetEdges.getD (p.1 % 8) []).getD ((q3FaceExtEdges.getD (p.2.1 % 6) ([], [])).1.getD k.1 0) 0
    let eB_idx := (q4FacetEdges.getD (p.2.2.1 % 8) []).getD ((q3FaceExtEdges.getD (p.2.2.2 % 6) ([], [])).1.getD k.1 0) 0
    let eA := q4Edges.getD eA_idx (0, 0)
    eA_idx = eB_idx ∧ ((u = eA.1 ∧ v = eA.2) ∨ (u = eA.2 ∧ v = eA.1)) := by
  fin_cases idx <;> fin_cases k <;> decide

lemma pairings24_face2_extA_match (idx : Fin 24) (k : Fin 8) :
    let p := pairings24.getD idx.1 (0, 0, 0, 0)
    let e3 := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    let u := vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).2 (natToVert 3 e3.1))
    let v := vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).2 (natToVert 3 e3.2))
    let eA_idx := (q4FacetEdges.getD (p.1 % 8) []).getD ((q3FaceExtEdges.getD (p.2.1 % 6) ([], [])).2.getD k.1 0) 0
    let eA := q4Edges.getD eA_idx (0, 0)
    (u = eA.1 ∧ v = eA.2) ∨ (u = eA.2 ∧ v = eA.1) := by
  fin_cases idx <;> fin_cases k <;> decide

lemma pairings24_face2_extB_match (idx : Fin 24) (k : Fin 8) :
    let p := pairings24.getD idx.1 (0, 0, 0, 0)
    let e3 := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    let u := vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).1 (natToVert 3 e3.1))
    let v := vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).1 (natToVert 3 e3.2))
    let eB_idx := (q4FacetEdges.getD (p.2.2.1 % 8) []).getD ((q3FaceExtEdges.getD (p.2.2.2 % 6) ([], [])).2.getD k.1 0) 0
    let eB := q4Edges.getD eB_idx (0, 0)
    (u = eB.1 ∧ v = eB.2) ∨ (u = eB.2 ∧ v = eB.1) := by
  fin_cases idx <;> fin_cases k <;> decide

/-- The `idx`-th oriented `Q₁` edge of `Q₃` (`idx : Fin 12`, matching `q3Q1Pairs`). -/
def edge1Subcube3 (idx : Fin 12) : OrientedSubcube 1 3 where
  dirs := ⟨fun _ => ⟨idx.1 / 4, by omega⟩, fun a b _ => Subsingleton.elim a b⟩
  base := natToVert 3 (q3Edges.getD idx.1 (0, 0)).1
  base_false := fun _ => by
    change natToVert 3 (q3Edges.getD idx.1 (0, 0)).1 ⟨idx.1 / 4, _⟩ = false
    fin_cases idx <;> decide

/-- The two perpendicular directions `(r0, r1)` (`r0 < r1`) of `edge1Subcube3 idx` in `Q₃`. -/
def edge1OtherDirs3 (idx : Fin 12) : Fin 3 × Fin 3 :=
  if idx.1 / 4 = 0 then (1, 2) else if idx.1 / 4 = 1 then (0, 2) else (0, 1)

lemma q3Q1Pairs_match (idx : Fin 12) :
    let item := q3Q1Pairs.getD idx.1 (0, [], [])
    let E1 := edge1Subcube3 idx
    let u := E1.base
    let v := flipCoord u (E1.dirs 0)
    let dirs := edge1OtherDirs3 idx
    let e0 := q3Edges.getD item.1 (0, 0)
    let eA0 := q3Edges.getD (item.2.1.getD 0 0) (0, 0)
    let eA1 := q3Edges.getD (item.2.1.getD 1 0) (0, 0)
    let eA2 := q3Edges.getD (item.2.1.getD 2 0) (0, 0)
    let eB0 := q3Edges.getD (item.2.2.getD 0 0) (0, 0)
    let eB1 := q3Edges.getD (item.2.2.getD 1 0) (0, 0)
    let eB2 := q3Edges.getD (item.2.2.getD 2 0) (0, 0)
    let uA := flipCoord u dirs.1
    let vA := flipCoord v dirs.1
    let uB := flipCoord u dirs.2
    let vB := flipCoord v dirs.2
    ((vertToNat u = e0.1 ∧ vertToNat v = e0.2) ∨ (vertToNat u = e0.2 ∧ vertToNat v = e0.1)) ∧
    ((vertToNat u = eA0.1 ∧ vertToNat uA = eA0.2) ∨ (vertToNat u = eA0.2 ∧ vertToNat uA = eA0.1)) ∧
    ((vertToNat v = eA1.1 ∧ vertToNat vA = eA1.2) ∨ (vertToNat v = eA1.2 ∧ vertToNat vA = eA1.1)) ∧
    ((vertToNat uA = eA2.1 ∧ vertToNat vA = eA2.2) ∨ (vertToNat uA = eA2.2 ∧ vertToNat vA = eA2.1)) ∧
    ((vertToNat u = eB0.1 ∧ vertToNat uB = eB0.2) ∨ (vertToNat u = eB0.2 ∧ vertToNat uB = eB0.1)) ∧
    ((vertToNat v = eB1.1 ∧ vertToNat vB = eB1.2) ∨ (vertToNat v = eB1.2 ∧ vertToNat vB = eB1.1)) ∧
    ((vertToNat uB = eB2.1 ∧ vertToNat vB = eB2.2) ∨ (vertToNat uB = eB2.2 ∧ vertToNat vB = eB2.1)) ∧
    item.1 < 12 ∧ item.2.1.length = 3 ∧ item.2.2.length = 3 ∧
    (∀ k < 3, item.2.1.getD k 0 < 12) ∧ (∀ k < 3, item.2.2.getD k 0 < 12) := by
  fin_cases idx <;> decide

lemma adj_iff_of_vertToNat_pair {d : ℕ} (K : SimpleGraph (QVert d))
    {a b : QVert d} {x y : ℕ}
    (h : (vertToNat a = x ∧ vertToNat b = y) ∨ (vertToNat a = y ∧ vertToNat b = x)) :
    K.Adj a b ↔ K.Adj (natToVert d x) (natToVert d y) := by
  rw [← natToVert_vertToNat a, ← natToVert_vertToNat b]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨fun h1 => K.adj_symm h1, fun h1 => K.adj_symm h1⟩

/-- Automorphism group of `Q_d`: coordinate permutation `π` together with coordinate flip vector `flip`. -/
@[ext]
structure AutQ (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  flip : QVert d

/-- Apply `g : AutQ d` to a vertex `v : QVert d`: `(g.apply v) i = xor (v (g.perm i)) (g.flip i)`. -/
def AutQ.apply {d : ℕ} (g : AutQ d) (v : QVert d) : QVert d :=
  fun i => xor (v (g.perm i)) (g.flip i)

/-- Inverse automorphism of `g : AutQ d`. -/
def AutQ.inv {d : ℕ} (g : AutQ d) : AutQ d where
  perm := g.perm.symm
  flip := fun i => g.flip (g.perm.symm i)

lemma AutQ.apply_inv_apply {d : ℕ} (g : AutQ d) (v : QVert d) :
    g.inv.apply (g.apply v) = v := by
  ext i
  simp only [AutQ.apply, AutQ.inv, Equiv.apply_symm_apply]
  cases v i <;> cases g.flip (g.perm.symm i) <;> rfl

lemma AutQ.apply_apply_inv {d : ℕ} (g : AutQ d) (v : QVert d) :
    g.apply (g.inv.apply v) = v := by
  ext i
  simp only [AutQ.apply, AutQ.inv, Equiv.symm_apply_apply]
  cases v i <;> cases g.flip i <;> rfl

def AutQ.equiv {d : ℕ} (g : AutQ d) : QVert d ≃ QVert d where
  toFun := g.apply
  invFun := g.inv.apply
  left_inv := g.apply_inv_apply
  right_inv := g.apply_apply_inv

lemma AutQ.apply_flipCoord {d : ℕ} (g : AutQ d) (v : QVert d) (i : Fin d) :
    g.apply (flipCoord v i) = flipCoord (g.apply v) (g.perm.symm i) := by
  ext j
  by_cases h : j = g.perm.symm i
  · subst h
    simp only [AutQ.apply, flipCoord_apply_self, Equiv.apply_symm_apply]
    cases v i <;> cases g.flip (g.perm.symm i) <;> rfl
  · have hne : g.perm j ≠ i := fun heq => h (by rw [← heq, Equiv.symm_apply_apply])
    simp only [AutQ.apply, flipCoord_apply_ne _ h, flipCoord_apply_ne _ hne]

/-- Pullback of a graph `K` on `Q_d` along `g : AutQ d`. -/
def AutQ.comap {d : ℕ} (g : AutQ d) (K : SimpleGraph (QVert d)) : SimpleGraph (QVert d) :=
  K.comap g.apply

instance AutQ.comap_decidableRel {d : ℕ} (g : AutQ d) (K : SimpleGraph (QVert d))
    [DecidableRel K.Adj] : DecidableRel (g.comap K).Adj :=
  SimpleGraph.instDecidableComapAdj g.apply K

lemma AutQ.comap_inv_comap {d : ℕ} (g : AutQ d) (K : SimpleGraph (QVert d)) :
    g.inv.comap (g.comap K) = K := by
  ext u v; simp [AutQ.comap, g.apply_apply_inv]

lemma AutQ.comap_le_hypercube {d : ℕ} (g : AutQ d) {K : SimpleGraph (QVert d)}
    (hK : K ≤ hypercubeGraph d) : g.comap K ≤ hypercubeGraph d := by
  intro u v hxy
  rcases hK hxy with ⟨i, hi⟩
  refine ⟨g.perm i, g.equiv.injective ?_⟩
  change g.apply v = g.apply (flipCoord u (g.perm i))
  rw [g.apply_flipCoord, Equiv.symm_apply_apply, hi]

lemma AutQ.comap_edgeCount {d : ℕ} (g : AutQ d) (K : SimpleGraph (QVert d)) [DecidableRel K.Adj] :
    edgeCount (g.comap K) = edgeCount K := by
  unfold edgeCount
  exact (SimpleGraph.Iso.comap g.equiv K).card_edgeFinset_eq

/-- Action of `g : AutQ d` on `OrientedSubcube k d`: maps `dirs` via `g.perm.symm` and resets
the active coordinates of `g.apply E.base` to `false`. -/
def AutQ.actSubcube {k d : ℕ} (g : AutQ d) (E : OrientedSubcube k d) : OrientedSubcube k d where
  dirs := E.dirs.trans g.perm.symm.toEmbedding
  base := fun j => if j ∈ Set.range (E.dirs.trans g.perm.symm.toEmbedding) then false else g.apply E.base j
  base_false := fun i => by simp

lemma AutQ.actSubcube_inv_act {k d : ℕ} (g : AutQ d) (E : OrientedSubcube k d) :
    g.inv.actSubcube (g.actSubcube E) = E := by
  refine OrientedSubcube.ext ?_ ?_
  · ext i; simp [AutQ.actSubcube, AutQ.inv]
  · ext j
    dsimp only [AutQ.actSubcube, AutQ.inv]
    by_cases hj : j ∈ Set.range E.dirs
    · rcases hj with ⟨i, rfl⟩
      have hmem : E.dirs i ∈ Set.range ((E.dirs.trans g.perm.symm.toEmbedding).trans g.perm.symm.symm.toEmbedding) :=
        ⟨i, by simp⟩
      rw [ite_eq_left hmem, E.base_false i]
    · have hmem1 : j ∉ Set.range ((E.dirs.trans g.perm.symm.toEmbedding).trans g.perm.symm.symm.toEmbedding) := by
        rintro ⟨i, hi⟩; simp at hi; exact hj ⟨i, hi⟩
      rw [ite_eq_right hmem1]
      have hmem2 : g.perm.symm j ∉ Set.range (E.dirs.trans g.perm.symm.toEmbedding) := by
        rintro ⟨i, hi⟩; simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hi
        exact hj ⟨i, g.perm.symm.injective hi⟩
      simp only [AutQ.apply, ite_eq_right hmem2, Equiv.apply_symm_apply]
      cases E.base j <;> cases g.flip (g.perm.symm j) <;> rfl

def AutQ.actSubcubeEquiv {k d : ℕ} (g : AutQ d) : OrientedSubcube k d ≃ OrientedSubcube k d where
  toFun := g.actSubcube
  invFun := g.inv.actSubcube
  left_inv := g.actSubcube_inv_act
  right_inv := fun E => by
    have h := g.inv.actSubcube_inv_act E
    have hinv2 : g.inv.inv = g := by
      cases g with | mk p fl =>
      unfold AutQ.inv; congr 1
      ext i; simp
    rwa [hinv2] at h

/-- Key equivariance identity: `g.apply (E.vertex x)` equals `(g.actSubcube E).vertex` at `x`
flipped on coordinates `i` where `g.flip (g.perm.symm (E.dirs i)) = true`. -/
lemma AutQ.apply_vertex_eq {k d : ℕ} (g : AutQ d) (E : OrientedSubcube k d) (x : QVert k) :
    g.apply (E.vertex x) =
      (g.actSubcube E).vertex (fun i => xor (x i) (g.flip (g.perm.symm (E.dirs i)))) := by
  ext j
  by_cases h : ∃ i : Fin k, g.perm.symm (E.dirs i) = j
  · rcases h with ⟨i, rfl⟩
    have hd : (g.actSubcube E).dirs i = g.perm.symm (E.dirs i) := rfl
    conv_rhs => rw [← hd]
    rw [(g.actSubcube E).vertex_dirs]
    simp only [AutQ.apply, Equiv.apply_symm_apply, E.vertex_dirs]
  · push Not at h
    have hnot_act : ∀ i : Fin k, (g.actSubcube E).dirs i ≠ j := h
    rw [(g.actSubcube E).vertex_other _ hnot_act]
    have hnot_range : j ∉ Set.range (E.dirs.trans g.perm.symm.toEmbedding) := by
      rintro ⟨i, hi⟩; exact h i hi
    dsimp only [AutQ.actSubcube]
    rw [ite_eq_right hnot_range]
    have hnot_E : ∀ i : Fin k, E.dirs i ≠ g.perm j := fun i hi =>
      h i (by rw [hi, Equiv.symm_apply_apply])
    simp only [AutQ.apply, E.vertex_other x hnot_E]

/-! ### Two-face automorphisms and mask-permutation indices -/

/-- Index `∈ Fin 8` inside `q2AutEdgePerms` / `q2ExtPerms` for a `Q₂` flip `(f0, f1)` (no axis swap). -/
def q2FlipIdx (f0 f1 : Bool) : Fin 8 :=
  match f0, f1 with
  | false, false => ⟨0, by decide⟩
  | true, false => ⟨2, by decide⟩
  | false, true => ⟨4, by decide⟩
  | true, true => ⟨6, by decide⟩

/-- Index `∈ Fin 8` for pure axis swap `(0 ↔ 1)` with no flips (`[2, 3, 0, 1]`). -/
def q2SwapIdx : Fin 8 := ⟨1, by decide⟩

lemma q2Flip_edge_match (f0 f1 : Bool) (k : Fin 4) :
    let h := q2FlipIdx f0 f1
    let e := q2Edges.getD k.1 (0, 0)
    let fl : QVert 2 → QVert 2 := fun x i => xor (x i) (if i.1 = 0 then f0 else f1)
    let u := vertToNat (fl (natToVert 2 e.1))
    let v := vertToNat (fl (natToVert 2 e.2))
    let e' := q2Edges.getD ((q2AutEdgePerms.getD h.1 []).getD k.1 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  cases f0 <;> cases f1 <;> fin_cases k <;> decide

lemma q2Flip_ext_match (f0 f1 : Bool) (k : Fin 8) :
    let h := q2FlipIdx f0 f1
    let e := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    let fl : QVert 3 → QVert 3 := fun x i =>
      if i.1 = 0 then xor (x 0) f0 else if i.1 = 1 then xor (x 1) f1 else x 2
    let u := vertToNat (fl (natToVert 3 e.1))
    let v := vertToNat (fl (natToVert 3 e.2))
    let e' := q3Edges.getD (extInQ3.getD ((q2ExtPerms.getD h.1 []).getD k.1 0) 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  cases f0 <;> cases f1 <;> fin_cases k <;> decide

lemma q2Swap_edge_match (k : Fin 4) :
    let e := q2Edges.getD k.1 (0, 0)
    let sw : QVert 2 → QVert 2 := fun x i => x ⟨1 - i.1, by omega⟩
    let u := vertToNat (sw (natToVert 2 e.1))
    let v := vertToNat (sw (natToVert 2 e.2))
    let e' := q2Edges.getD ((q2AutEdgePerms.getD q2SwapIdx.1 []).getD k.1 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  fin_cases k <;> decide

lemma q2Swap_ext_match (k : Fin 8) :
    let e := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    let sw : QVert 3 → QVert 3 := fun x i =>
      if i.1 = 0 then x 1 else if i.1 = 1 then x 0 else x 2
    let u := vertToNat (sw (natToVert 3 e.1))
    let v := vertToNat (sw (natToVert 3 e.2))
    let e' := q3Edges.getD (extInQ3.getD ((q2ExtPerms.getD q2SwapIdx.1 []).getD k.1 0) 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  fin_cases k <;> decide

/-- The same oriented two-dimensional face with its two coordinate directions exchanged. -/
def swapOrientedQ2 {n : ℕ} (E2 : OrientedSubcube 2 n) : OrientedSubcube 2 n where
  dirs := ⟨fun i => E2.dirs ⟨1 - i.1, by omega⟩, fun a b hab => by
    have := E2.dirs.injective hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  base := E2.base
  base_false := fun i => E2.base_false ⟨1 - i.1, by omega⟩

lemma swapOrientedQ2_vertex {n : ℕ} (E2 : OrientedSubcube 2 n) (x : QVert 2) :
    (swapOrientedQ2 E2).vertex x = E2.vertex (fun i => x ⟨1 - i.1, by omega⟩) := by
  ext j
  by_cases h : ∃ i : Fin 2, E2.dirs i = j
  · rcases h with ⟨i, rfl⟩
    have hd : (swapOrientedQ2 E2).dirs ⟨1 - i.1, by omega⟩ = E2.dirs i := by
      fin_cases i <;> rfl
    conv_lhs => rw [← hd]
    rw [(swapOrientedQ2 E2).vertex_dirs, E2.vertex_dirs]
  · push Not at h
    rw [(swapOrientedQ2 E2).vertex_other _ (fun i => h ⟨1 - i.1, by omega⟩), E2.vertex_other _ h]
    rfl

lemma q2FlipIdx_edge_perm (f0 f1 : Bool) :
    (q2AutEdgePerms.getD (q2FlipIdx f0 f1).1 []).length = 4 ∧
    ∀ k < 4, k ∈ q2AutEdgePerms.getD (q2FlipIdx f0 f1).1 [] := by
  cases f0 <;> cases f1 <;> decide

lemma q2FlipIdx_ext_perm (f0 f1 : Bool) :
    (q2ExtPerms.getD (q2FlipIdx f0 f1).1 []).length = 8 ∧
    ∀ k < 8, k ∈ q2ExtPerms.getD (q2FlipIdx f0 f1).1 [] := by
  cases f0 <;> cases f1 <;> decide

/-- The two coordinate directions complementary to an oriented two-face of `Q₄`. -/
def otherDirs2 (E2 : OrientedSubcube 2 4) : Fin 4 × Fin 4 :=
  let s := (List.finRange 4).filter fun d => decide (d ≠ E2.dirs 0 ∧ d ≠ E2.dirs 1)
  (s.getD 0 0, s.getD 1 1)

lemma otherDirs2_face2 (idx : Fin 24) :
    otherDirs2 (face2Subcube4 idx) = face2FixedDirs idx ∧
    otherDirs2 (swapOrientedQ2 (face2Subcube4 idx)) = face2FixedDirs idx := by
  fin_cases idx <;> decide

private lemma fin4_two_remaining :
    ∀ (x y c d z : Fin 4),
      c ≠ x → c ≠ y → d ≠ x → d ≠ y → c ≠ d → x ≠ y →
      z ≠ x → z ≠ y → z = c ∨ z = d := by
  decide

lemma otherDirs2_act (g : AutQ 4) (E2 : OrientedSubcube 2 4) :
    (otherDirs2 (g.actSubcube E2) = (g.perm.symm (otherDirs2 E2).1, g.perm.symm (otherDirs2 E2).2)) ∨
    (otherDirs2 (g.actSubcube E2) = (g.perm.symm (otherDirs2 E2).2, g.perm.symm (otherDirs2 E2).1)) := by
  -- Both sides are the two distinct elements of Fin 4 \ {g.perm.symm (E2.dirs 0), g.perm.symm (E2.dirs 1)}!
  have hmem : ∀ (F : OrientedSubcube 2 4),
      (otherDirs2 F).1 ≠ F.dirs 0 ∧ (otherDirs2 F).1 ≠ F.dirs 1 ∧
      (otherDirs2 F).2 ≠ F.dirs 0 ∧ (otherDirs2 F).2 ≠ F.dirs 1 ∧
      (otherDirs2 F).1 ≠ (otherDirs2 F).2 := by
    intro F
    have h01 : F.dirs 0 ≠ F.dirs 1 := fun h => by have := F.dirs.injective h; omega
    generalize hd0 : F.dirs 0 = d0 at h01 ⊢
    generalize hd1 : F.dirs 1 = d1 at h01 ⊢
    unfold otherDirs2
    rw [hd0, hd1]
    fin_cases d0 <;> fin_cases d1 <;> simp_all <;> decide
  have h1 := hmem E2
  have h2 := hmem (g.actSubcube E2)
  set a := (otherDirs2 (g.actSubcube E2)).1
  set b := (otherDirs2 (g.actSubcube E2)).2
  set c := g.perm.symm (otherDirs2 E2).1
  set d := g.perm.symm (otherDirs2 E2).2
  set x := g.perm.symm (E2.dirs 0)
  set y := g.perm.symm (E2.dirs 1)
  have hcx : c ≠ x := fun h => h1.1 (g.perm.symm.injective h)
  have hcy : c ≠ y := fun h => h1.2.1 (g.perm.symm.injective h)
  have hdx : d ≠ x := fun h => h1.2.2.1 (g.perm.symm.injective h)
  have hdy : d ≠ y := fun h => h1.2.2.2.1 (g.perm.symm.injective h)
  have hcd : c ≠ d := fun h => h1.2.2.2.2 (g.perm.symm.injective h)
  have hxy : x ≠ y := fun h => by
    have := E2.dirs.injective (g.perm.symm.injective h); omega
  have hax : a ≠ x := h2.1
  have hay : a ≠ y := h2.2.1
  have hbx : b ≠ x := h2.2.2.1
  have hby : b ≠ y := h2.2.2.2.1
  have hab : a ≠ b := h2.2.2.2.2
  have hfour : ∀ z : Fin 4, z ≠ x → z ≠ y → z = c ∨ z = d :=
    fun z hzx hzy => fin4_two_remaining x y c d z hcx hcy hdx hdy hcd hxy hzx hzy
  rcases hfour a hax hay with ha | ha <;> rcases hfour b hbx hby with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · left; exact Prod.ext ha hb
  · right; exact Prod.ext ha hb
  · exact absurd (ha.trans hb.symm) hab

lemma face2Pair_inj_decide :
    ∀ (i j : Fin 24) (bi bj : Bool),
      let E1 := if bi then swapOrientedQ2 (face2Subcube4 i) else face2Subcube4 i
      let E2 := if bj then swapOrientedQ2 (face2Subcube4 j) else face2Subcube4 j
      E1.dirs 0 = E2.dirs 0 → E1.dirs 1 = E2.dirs 1 →
      vertToNat E1.base = vertToNat E2.base → i = j ∧ bi = bj := by
  decide

/-- Bijection between `Fin 24 × Bool` and `OrientedSubcube 2 4`: `(idx, false) ↦ face2Subcube4 idx`,
`(idx, true) ↦ swapOrientedQ2 (face2Subcube4 idx)`. -/
noncomputable def face2PairEquiv : Fin 24 × Bool ≃ OrientedSubcube 2 4 := by
  let f : Fin 24 × Bool → OrientedSubcube 2 4 := fun p =>
    if p.2 then swapOrientedQ2 (face2Subcube4 p.1) else face2Subcube4 p.1
  have hinj : Function.Injective f := by
    intro p q hpq
    rcases p with ⟨i, bi⟩
    rcases q with ⟨j, bj⟩
    have hd0 : (f (i, bi)).dirs 0 = (f (j, bj)).dirs 0 := congrArg (fun E => E.dirs 0) hpq
    have hd1 : (f (i, bi)).dirs 1 = (f (j, bj)).dirs 1 := congrArg (fun E => E.dirs 1) hpq
    have hbv : vertToNat (f (i, bi)).base = vertToNat (f (j, bj)).base :=
      congrArg (fun E => vertToNat E.base) hpq
    have h := face2Pair_inj_decide i j bi bj hd0 hd1 hbv
    exact Prod.ext h.1 h.2
  have hcard : Fintype.card (OrientedSubcube 2 4) = 48 := by
    rw [card_orientedSubcube]; decide
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hcard]⟩)

noncomputable def q4FacetEdgeSub1 (f : Fin 8) (idx : Fin 12) : OrientedSubcube 1 4 where
  dirs := (edge1Subcube3 idx).dirs.trans (facetSubcube f).dirs
  base := (facetSubcube f).vertex (edge1Subcube3 idx).base
  base_false := fun i => by
    simp only [Function.Embedding.trans_apply, (facetSubcube f).vertex_dirs,
      (edge1Subcube3 idx).base_false]

noncomputable def q4Q1ToTriple (q : (Fin 8 × Fin 12) × Bool) :
    OrientedSubcube 1 4 × Fin 4 × Fin 4 :=
  let E1 := q4FacetEdgeSub1 q.1.1 q.1.2
  let dA := (facetSubcube q.1.1).dirs (edge1OtherDirs3 q.1.2).1
  let dB := (facetSubcube q.1.1).dirs (edge1OtherDirs3 q.1.2).2
  if q.2 then (E1, dB, dA) else (E1, dA, dB)

noncomputable def q4Q1ValidTriples : Finset (OrientedSubcube 1 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun t => t.2.1 ≠ t.1.dirs 0 ∧ t.2.2 ≠ t.1.dirs 0 ∧ t.2.1 ≠ t.2.2

lemma q4Q1ToTriple_mem (q : (Fin 8 × Fin 12) × Bool) :
    q4Q1ToTriple q ∈ q4Q1ValidTriples := by
  unfold q4Q1ValidTriples
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases q with ⟨⟨f, idx⟩, sw⟩
  have h1 : (edge1OtherDirs3 idx).1 ≠ (edge1Subcube3 idx).dirs 0 := by fin_cases idx <;> decide
  have h2 : (edge1OtherDirs3 idx).2 ≠ (edge1Subcube3 idx).dirs 0 := by fin_cases idx <;> decide
  have h12 : (edge1OtherDirs3 idx).1 ≠ (edge1OtherDirs3 idx).2 := by fin_cases idx <;> decide
  have hd1 : (facetSubcube f).dirs (edge1OtherDirs3 idx).1 ≠
      (facetSubcube f).dirs ((edge1Subcube3 idx).dirs 0) :=
    fun h => h1 ((facetSubcube f).dirs.injective h)
  have hd2 : (facetSubcube f).dirs (edge1OtherDirs3 idx).2 ≠
      (facetSubcube f).dirs ((edge1Subcube3 idx).dirs 0) :=
    fun h => h2 ((facetSubcube f).dirs.injective h)
  have hd12 : (facetSubcube f).dirs (edge1OtherDirs3 idx).1 ≠
      (facetSubcube f).dirs (edge1OtherDirs3 idx).2 :=
    fun h => h12 ((facetSubcube f).dirs.injective h)
  cases sw
  · exact ⟨hd1, hd2, hd12⟩
  · exact ⟨hd2, hd1, hd12.symm⟩

lemma q4Q1ToTriple_inj : Function.Injective q4Q1ToTriple := by
  intro q1 q2 heq
  rcases q1 with ⟨⟨f1, idx1⟩, sw1⟩
  rcases q2 with ⟨⟨f2, idx2⟩, sw2⟩
  have hdir : (q4Q1ToTriple ((f1, idx1), sw1)).1.dirs 0 = (q4Q1ToTriple ((f2, idx2), sw2)).1.dirs 0 :=
    congrArg (fun t => t.1.dirs 0) heq
  have hbase : (q4Q1ToTriple ((f1, idx1), sw1)).1.base = (q4Q1ToTriple ((f2, idx2), sw2)).1.base :=
    congrArg (fun t => t.1.base) heq
  have hcA : (q4Q1ToTriple ((f1, idx1), sw1)).2.1 = (q4Q1ToTriple ((f2, idx2), sw2)).2.1 :=
    congrArg (fun t => t.2.1) heq
  have hcB : (q4Q1ToTriple ((f1, idx1), sw1)).2.2 = (q4Q1ToTriple ((f2, idx2), sw2)).2.2 :=
    congrArg (fun t => t.2.2) heq
  have hnot_fac : ∀ (f : Fin 8) (i : Fin 3), (facetSubcube f).dirs i ≠ ⟨f.1 / 2, by omega⟩ := by
    intro f i hi
    have hv := congrArg Fin.val hi
    change (rem3Of4 ⟨f.1 / 2, by omega⟩ i).1 = f.1 / 2 at hv
    rw [rem3Of4_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  have hdf_eq : f1.1 / 2 = f2.1 / 2 := by
    have hmem1 := q4Q1ToTriple_mem ((f1, idx1), sw1)
    unfold q4Q1ValidTriples at hmem1
    rw [Finset.mem_filter] at hmem1
    set d0 := (q4Q1ToTriple ((f1, idx1), sw1)).1.dirs 0
    set dA := (q4Q1ToTriple ((f1, idx1), sw1)).2.1
    set dB := (q4Q1ToTriple ((f1, idx1), sw1)).2.2
    have h1d0 : d0 ≠ ⟨f1.1 / 2, by omega⟩ := by cases sw1 <;> exact hnot_fac f1 _
    have h1dA : dA ≠ ⟨f1.1 / 2, by omega⟩ := by cases sw1 <;> exact hnot_fac f1 _
    have h1dB : dB ≠ ⟨f1.1 / 2, by omega⟩ := by cases sw1 <;> exact hnot_fac f1 _
    have h2d0 : d0 ≠ ⟨f2.1 / 2, by omega⟩ := by rw [hdir]; cases sw2 <;> exact hnot_fac f2 _
    have h2dA : dA ≠ ⟨f2.1 / 2, by omega⟩ := by rw [hcA]; cases sw2 <;> exact hnot_fac f2 _
    have h2dB : dB ≠ ⟨f2.1 / 2, by omega⟩ := by rw [hcB]; cases sw2 <;> exact hnot_fac f2 _
    have hfin : ∀ (a b c x y : Fin 4), a ≠ b → a ≠ c → b ≠ c →
        x ≠ a → x ≠ b → x ≠ c → y ≠ a → y ≠ b → y ≠ c → x = y := by
      decide
    exact congrArg Fin.val (hfin d0 dA dB ⟨f1.1 / 2, by omega⟩ ⟨f2.1 / 2, by omega⟩
      hmem1.2.1.symm hmem1.2.2.1.symm hmem1.2.2.2 h1d0.symm h1dA.symm h1dB.symm h2d0.symm h2dA.symm h2dB.symm)
  have hbase_at : ∀ (f : Fin 8) (idx : Fin 12) (sw : Bool),
      (q4Q1ToTriple ((f, idx), sw)).1.base ⟨f.1 / 2, by omega⟩ = decide (f.1 % 2 = 1) := by
    intro f idx sw
    have hfst : (q4Q1ToTriple ((f, idx), sw)).1 = q4FacetEdgeSub1 f idx := by
      cases sw <;> rfl
    rw [hfst]
    dsimp only [q4FacetEdgeSub1]
    rw [(facetSubcube f).vertex_other _ (hnot_fac f)]
    simp [facetSubcube]
  have hb_eq : f1.1 % 2 = f2.1 % 2 := by
    have hval := congrFun hbase ⟨f1.1 / 2, by omega⟩
    have hother1 := hbase_at f1 idx1 sw1
    have hother2 : (q4Q1ToTriple ((f2, idx2), sw2)).1.base ⟨f1.1 / 2, by omega⟩ = decide (f2.1 % 2 = 1) := by
      have hfin_eq : (⟨f1.1 / 2, by omega⟩ : Fin 4) = ⟨f2.1 / 2, by omega⟩ := Fin.ext hdf_eq
      rw [hfin_eq]
      exact hbase_at f2 idx2 sw2
    rw [hother1, hother2] at hval
    by_cases h1 : f1.1 % 2 = 1 <;> by_cases h2 : f2.1 % 2 = 1
    · omega
    · simp_all
    · simp_all
    · omega
  have hf_eq : f1 = f2 := Fin.ext (by omega)
  subst hf_eq
  have hsw_eq : sw1 = sw2 := by
    have hlt_rem : ∀ (a b : Fin 3), a.1 < b.1 →
        ((facetSubcube f1).dirs a).1 < ((facetSubcube f1).dirs b).1 := by
      intro a b hab
      change (rem3Of4 ⟨f1.1 / 2, by omega⟩ a).1 < (rem3Of4 ⟨f1.1 / 2, by omega⟩ b).1
      rw [rem3Of4_val, rem3Of4_val]
      dsimp only
      split_ifs <;> omega
    have hord : ∀ idx : Fin 12, (edge1OtherDirs3 idx).1.1 < (edge1OtherDirs3 idx).2.1 := by
      intro idx; fin_cases idx <;> decide
    have h1lt := hlt_rem _ _ (hord idx1)
    have h2lt := hlt_rem _ _ (hord idx2)
    cases sw1 <;> cases sw2
    · rfl
    · exfalso
      simp only [q4Q1ToTriple, Bool.false_eq_true, ↓reduceIte] at hcA hcB
      rw [hcA, hcB] at h1lt; omega
    · exfalso
      simp only [q4Q1ToTriple, Bool.false_eq_true, ↓reduceIte] at hcA hcB
      rw [hcA, hcB] at h1lt; omega
    · rfl
  subst hsw_eq
  have hdir3 : (edge1Subcube3 idx1).dirs 0 = (edge1Subcube3 idx2).dirs 0 := by
    apply (facetSubcube f1).dirs.injective
    cases sw1 <;> exact hdir
  have hbase3 : (edge1Subcube3 idx1).base = (edge1Subcube3 idx2).base := by
    apply (facetSubcube f1).vertex_injective
    cases sw1 <;> exact hbase
  have hidx_eq : idx1 = idx2 := by
    have hd12 : idx1.1 / 4 = idx2.1 / 4 := congrArg Fin.val hdir3
    have hbv : vertToNat (edge1Subcube3 idx1).base = vertToNat (edge1Subcube3 idx2).base :=
      congrArg vertToNat hbase3
    have hlt8 : ∀ j : Fin 12, (q3Edges.getD j.1 (0, 0)).1 < 8 := by decide
    have h1 : vertToNat (edge1Subcube3 idx1).base = (q3Edges.getD idx1.1 (0, 0)).1 :=
      vertToNat_natToVert (hlt8 idx1)
    have h2 : vertToNat (edge1Subcube3 idx2).base = (q3Edges.getD idx2.1 (0, 0)).1 :=
      vertToNat_natToVert (hlt8 idx2)
    rw [h1, h2] at hbv
    have hinj3 : ∀ a b : Fin 12, a.1 / 4 = b.1 / 4 →
        (q3Edges.getD a.1 (0, 0)).1 = (q3Edges.getD b.1 (0, 0)).1 → a = b := by decide
    exact hinj3 idx1 idx2 hd12 hbv
  subst hidx_eq
  rfl

private lemma q4Q1ValidTriples_card : q4Q1ValidTriples.card = 192 := by
  have h1 : q4Q1ValidTriples.card =
      ∑ E1 : OrientedSubcube 1 4,
        (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
          p.1 ≠ E1.dirs 0 ∧ p.2 ≠ E1.dirs 0 ∧ p.1 ≠ p.2).card := by
    simp only [q4Q1ValidTriples, Finset.card_filter, Fintype.sum_prod_type]
  have hfib : ∀ E1 : OrientedSubcube 1 4,
      (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
        p.1 ≠ E1.dirs 0 ∧ p.2 ≠ E1.dirs 0 ∧ p.1 ≠ p.2).card = 6 := by
    intro E1
    generalize E1.dirs 0 = d0
    fin_cases d0 <;> decide
  rw [h1]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_orientedSubcube]
  decide

private lemma finset_surj_of_inj_card {α β : Type*} [Fintype α]
    (f : α → β) (s : Finset β)
    (hmem : ∀ a, f a ∈ s) (hinj : Function.Injective f) (hcard : s.card ≤ Fintype.card α) :
    ∀ b ∈ s, ∃ a, ∃ (_ : a ∈ (Finset.univ : Finset α)), f a = b := by
  classical
  have himg : Finset.univ.image f = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact hmem a
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      exact hcard
  intro b hb
  rw [← himg] at hb
  rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
  exact ⟨a, ha, rfl⟩

lemma q4Q1ToTriple_surj :
    ∀ t ∈ q4Q1ValidTriples, ∃ q, ∃ (_ : q ∈ (Finset.univ : Finset ((Fin 8 × Fin 12) × Bool))),
      q4Q1ToTriple q = t :=
  finset_surj_of_inj_card q4Q1ToTriple q4Q1ValidTriples q4Q1ToTriple_mem q4Q1ToTriple_inj (by
    rw [q4Q1ValidTriples_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool])

end TruthMines.Core.Combinatorics.Hypercube
