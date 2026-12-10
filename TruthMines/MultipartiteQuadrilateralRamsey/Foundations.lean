module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2

/-!
# Foundations for Multipartite Quadrilateral Ramsey Numbers

This module formalizes the complete balanced `p`-partite graph `K_n^p` on `Fin p × Fin n`,
`k`-edge-colorings via unordered vertex pairs `Sym2 V → Fin k`, monochromatic copies of the
quadrilateral (`C_4`), and the `p`-partite quadrilateral Ramsey predicate `r_p(C_4, k) ≤ n`
studied by Dybizbański and Rowshan (*Australas. J. Combin.* 94(2), 258–266, 2026).

We also establish:
* monotonicity in the part size `n`, the number of parts `p`, and the number of colors `k`;
* the collapse equivalence `r_p(C_4, k) = 1 ↔ R_k(C_4) ≤ p` (Dybizbański–Rowshan Lemma 3.1);
* an `O(k · (p n)^3)` decidable common-neighbor criterion certifying quadrilateral-free
  symmetric matrix colorings in pure kernel arithmetic (`decide`), both in monolithic and
  row-factored form.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.MultipartiteQuadrilateralRamsey

/-- A simple graph `G` contains a quadrilateral (`C_4`) if there exist four pairwise distinct
vertices forming a four-cycle in `G`. -/
def HasQuadrilateral {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, [a, b, c, d].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

/-- Because `G` is loopless, adjacent vertices are automatically distinct, so a four-cycle
`(a, b, c, d)` is nondegenerate if and only if its opposite vertices satisfy `a ≠ c` and `b ≠ d`. -/
theorem hasQuadrilateral_iff {V : Type*} (G : SimpleGraph V) :
    HasQuadrilateral G ↔
      ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  constructor
  · rintro ⟨a, b, c, d, hnd, hab, hbc, hcd, hda⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    exact ⟨a, b, c, d, hnd.1.2.1, hnd.2.1.2, hab, hbc, hcd, hda⟩
  · rintro ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
    refine ⟨a, b, c, d, ?_, hab, hbc, hcd, hda⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨G.ne_of_adj hab, hac, (G.ne_of_adj hda).symm⟩,
      ⟨G.ne_of_adj hbc, hbd⟩, G.ne_of_adj hcd⟩

/-- Any injective adjacency-preserving map carries quadrilaterals forward. -/
theorem HasQuadrilateral.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hinj : Function.Injective f)
    (hadj : ∀ {x y : V}, G.Adj x y → H.Adj (f x) (f y))
    (hq : HasQuadrilateral G) : HasQuadrilateral H := by
  rw [hasQuadrilateral_iff] at hq ⊢
  rcases hq with ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
  exact ⟨f a, f b, f c, f d, fun h => hac (hinj h), fun h => hbd (hinj h),
    hadj hab, hadj hbc, hadj hcd, hadj hda⟩

/-- The monochromatic subgraph in color `i` determined by an edge coloring `c : Sym2 V → Fin k`
of a base graph `G`. -/
def colorGraph {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (c : Sym2 V → Fin k) (i : Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c s(u, v) = i
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- Build an unordered-pair edge coloring `Sym2 V → Fin k` from a symmetric binary function. -/
def coloringOfSymm {V : Type*} {k : ℕ} (f : V → V → Fin k)
    (hf : ∀ u v : V, f u v = f v u) : Sym2 V → Fin k :=
  Sym2.lift ⟨f, hf⟩

@[simp]
theorem coloringOfSymm_mk {V : Type*} {k : ℕ} (f : V → V → Fin k)
    (hf : ∀ u v : V, f u v = f v u) (u v : V) :
    coloringOfSymm f hf s(u, v) = f u v :=
  rfl

/-- The complete balanced `p`-partite graph `K_n^p` on `Fin p × Fin n`, with `p` independent
parts each of cardinality `n`. -/
def completeMultipartiteGraph (p n : ℕ) : SimpleGraph (Fin p × Fin n) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

@[simp]
theorem completeMultipartiteGraph_adj {p n : ℕ} (u v : Fin p × Fin n) :
    (completeMultipartiteGraph p n).Adj u v ↔ u.1 ≠ v.1 :=
  Iff.rfl

/-- `MultipartiteQuadrilateralRamseyUpper p k n` expresses `r_p(C_4, k) ≤ n` (with `n ≥ 1`):
every `k`-coloring of the edges of `K_n^p` contains a monochromatic quadrilateral. -/
def MultipartiteQuadrilateralRamseyUpper (p k n : ℕ) : Prop :=
  0 < n ∧ ∀ c : Sym2 (Fin p × Fin n) → Fin k,
    ∃ i : Fin k, HasQuadrilateral (colorGraph (completeMultipartiteGraph p n) c i)

/-- `MultipartiteQuadrilateralRamseyExact p k n` expresses `r_p(C_4, k) = n`:
`n ≥ 1` forces a monochromatic quadrilateral in every `k`-coloring of `K_n^p`, and no smaller
positive part size `m < n` has this property. -/
def MultipartiteQuadrilateralRamseyExact (p k n : ℕ) : Prop :=
  MultipartiteQuadrilateralRamseyUpper p k n ∧
    ∀ m : ℕ, 0 < m → m < n → ¬ MultipartiteQuadrilateralRamseyUpper p k m

/-- Classical multicolor quadrilateral Ramsey upper-bound predicate `R_k(C_4) ≤ m` (with `m ≥ 1`):
every `k`-coloring of the complete graph `K_m` contains a monochromatic quadrilateral. -/
def ClassicalQuadrilateralRamseyUpper (k m : ℕ) : Prop :=
  0 < m ∧ ∀ c : Sym2 (Fin m) → Fin k,
    ∃ i : Fin k, HasQuadrilateral (colorGraph (⊤ : SimpleGraph (Fin m)) c i)

/-- `R_k(C_4) = m` for classical multicolor quadrilateral Ramsey numbers. -/
def ClassicalQuadrilateralRamseyExact (k m : ℕ) : Prop :=
  ClassicalQuadrilateralRamseyUpper k m ∧
    ∀ s : ℕ, 0 < s → s < m → ¬ ClassicalQuadrilateralRamseyUpper k s

/-- Monotonicity of `MultipartiteQuadrilateralRamseyUpper` in the part size `n`. -/
theorem MultipartiteQuadrilateralRamseyUpper.mono_partSize {p k n₁ n₂ : ℕ}
    (hn : n₁ ≤ n₂) (h : MultipartiteQuadrilateralRamseyUpper p k n₁) :
    MultipartiteQuadrilateralRamseyUpper p k n₂ := by
  refine ⟨Nat.lt_of_lt_of_le h.1 hn, fun c => ?_⟩
  let emb : Fin p × Fin n₁ → Fin p × Fin n₂ := fun u => (u.1, Fin.castLE hn u.2)
  have hinj : Function.Injective emb := fun _ _ huv =>
    Prod.ext (Prod.mk.inj huv).1 (Fin.castLE_injective hn (Prod.mk.inj huv).2)
  rcases h.2 (fun e => c (Sym2.map emb e)) with ⟨i, hq⟩
  refine ⟨i, hq.map emb hinj ?_⟩
  intro _ _ hxy
  exact ⟨hxy.1, hxy.2⟩

/-- Monotonicity of `MultipartiteQuadrilateralRamseyUpper` in the part count `p`
(`r_{p₂}(C_4, k) ≤ r_{p₁}(C_4, k)` when `p₁ ≤ p₂`). -/
theorem MultipartiteQuadrilateralRamseyUpper.mono_partCount {p₁ p₂ k n : ℕ}
    (hp : p₁ ≤ p₂) (h : MultipartiteQuadrilateralRamseyUpper p₁ k n) :
    MultipartiteQuadrilateralRamseyUpper p₂ k n := by
  refine ⟨h.1, fun c => ?_⟩
  let emb : Fin p₁ × Fin n → Fin p₂ × Fin n := fun u => (Fin.castLE hp u.1, u.2)
  have hinj : Function.Injective emb := fun _ _ huv =>
    Prod.ext (Fin.castLE_injective hp (Prod.mk.inj huv).1) (Prod.mk.inj huv).2
  rcases h.2 (fun e => c (Sym2.map emb e)) with ⟨i, hq⟩
  refine ⟨i, hq.map emb hinj ?_⟩
  intro _ _ hxy
  exact ⟨fun heq => hxy.1 (Fin.castLE_injective hp heq), hxy.2⟩

/-- Monotonicity of `MultipartiteQuadrilateralRamseyUpper` in the color count `k`
(`r_p(C_4, k₁) ≤ r_p(C_4, k₂)` when `k₁ ≤ k₂`). -/
theorem MultipartiteQuadrilateralRamseyUpper.mono_colors {p k₁ k₂ n : ℕ}
    (hk : k₁ ≤ k₂) (h : MultipartiteQuadrilateralRamseyUpper p k₂ n) :
    MultipartiteQuadrilateralRamseyUpper p k₁ n := by
  refine ⟨h.1, fun c => ?_⟩
  rcases h.2 (fun e => Fin.castLE hk (c e)) with ⟨i, hq⟩
  rw [hasQuadrilateral_iff] at hq
  rcases hq with ⟨a, b, d, e, had, hbe, hab, hbd, hde, hea⟩
  refine ⟨c s(a, b), ?_⟩
  rw [hasQuadrilateral_iff]
  have hi : Fin.castLE hk (c s(a, b)) = i := hab.2
  refine ⟨a, b, d, e, had, hbe, ⟨hab.1, rfl⟩,
    ⟨hbd.1, Fin.castLE_injective hk (hbd.2.trans hi.symm)⟩,
    ⟨hde.1, Fin.castLE_injective hk (hde.2.trans hi.symm)⟩,
    ⟨hea.1, Fin.castLE_injective hk (hea.2.trans hi.symm)⟩⟩

/-- Monotonicity of `ClassicalQuadrilateralRamseyUpper` in the vertex count `m`. -/
theorem ClassicalQuadrilateralRamseyUpper.mono_order {k m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (h : ClassicalQuadrilateralRamseyUpper k m₁) :
    ClassicalQuadrilateralRamseyUpper k m₂ := by
  refine ⟨Nat.lt_of_lt_of_le h.1 hm, fun c => ?_⟩
  let emb : Fin m₁ → Fin m₂ := Fin.castLE hm
  have hinj : Function.Injective emb := Fin.castLE_injective hm
  rcases h.2 (fun e => c (Sym2.map emb e)) with ⟨i, hq⟩
  refine ⟨i, hq.map emb hinj ?_⟩
  intro _ _ hxy
  exact ⟨fun heq => hxy.1 (hinj heq), hxy.2⟩

/-- Dybizbański–Rowshan Lemma 3.1: for positive `p`, `r_p(C_4, k) ≤ 1` if and only if
`R_k(C_4) ≤ p`, because `K_1^p` is isomorphic to the complete graph `K_p`. -/
theorem multipartiteQuadrilateralRamseyUpper_one_iff {p k : ℕ} (hp : 0 < p) :
    MultipartiteQuadrilateralRamseyUpper p k 1 ↔ ClassicalQuadrilateralRamseyUpper k p := by
  constructor
  · intro h
    refine ⟨hp, fun c => ?_⟩
    let toK : Fin p × Fin 1 → Fin p := Prod.fst
    have hinj : Function.Injective toK := fun u v huv =>
      Prod.ext huv (Subsingleton.elim u.2 v.2)
    rcases h.2 (fun e => c (Sym2.map toK e)) with ⟨i, hq⟩
    refine ⟨i, hq.map toK hinj ?_⟩
    intro _ _ hxy
    exact ⟨hxy.1, hxy.2⟩
  · intro h
    refine ⟨Nat.zero_lt_one, fun c => ?_⟩
    let fromK : Fin p → Fin p × Fin 1 := fun x => (x, ⟨0, Nat.zero_lt_one⟩)
    have hinj : Function.Injective fromK := fun _ _ hxy => congrArg Prod.fst hxy
    rcases h.2 (fun e => c (Sym2.map fromK e)) with ⟨i, hq⟩
    refine ⟨i, hq.map fromK hinj ?_⟩
    intro _ _ hxy
    exact ⟨hxy.1, hxy.2⟩

/-- Any upper bound at part size `1` is automatically exact. -/
theorem multipartiteQuadrilateralRamseyExact_of_upper_one {p k : ℕ}
    (h : MultipartiteQuadrilateralRamseyUpper p k 1) :
    MultipartiteQuadrilateralRamseyExact p k 1 :=
  ⟨h, fun _ hm hlt => absurd (Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ hlt)) (Nat.lt_irrefl 0)⟩

/-- Exactness criterion at `m + 1`: combine an upper bound at `m + 1` with a counterexample
at `m`. -/
theorem multipartiteQuadrilateralRamseyExact_succ {p k m : ℕ}
    (hup : MultipartiteQuadrilateralRamseyUpper p k (m + 1))
    (hlow : ¬ MultipartiteQuadrilateralRamseyUpper p k m) :
    MultipartiteQuadrilateralRamseyExact p k (m + 1) :=
  ⟨hup, fun _ _ hlt hs => hlow (hs.mono_partSize (Nat.le_of_lt_succ hlt))⟩

/-- Exactness criterion for classical quadrilateral Ramsey numbers at `m + 1`. -/
theorem classicalQuadrilateralRamseyExact_succ {k m : ℕ}
    (hup : ClassicalQuadrilateralRamseyUpper k (m + 1))
    (hlow : ¬ ClassicalQuadrilateralRamseyUpper k m) :
    ClassicalQuadrilateralRamseyExact k (m + 1) :=
  ⟨hup, fun _ _ hlt hs => hlow (hs.mono_order (Nat.le_of_lt_succ hlt))⟩

/-! ## Fast Kernel-Decidable Witness Verification (`O(k · (p n)^3)`) -/

/-- Decode a flat index `idx : Fin (p * n)` into `(part, offset) : Fin p × Fin n` when `0 < n`. -/
def decodeMultipartiteVertex {p n : ℕ} (hn : 0 < n) (idx : Fin (p * n)) : Fin p × Fin n :=
  (⟨idx.1 / n, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm])⟩,
   ⟨idx.1 % n, Nat.mod_lt _ hn⟩)

/-- Encode `(part, offset) : Fin p × Fin n` into a flat index `Fin (p * n)`. -/
def encodeMultipartiteVertex {p n : ℕ} (u : Fin p × Fin n) : Fin (p * n) :=
  ⟨u.1.1 * n + u.2.1, by
    calc u.1.1 * n + u.2.1 < u.1.1 * n + n := Nat.add_lt_add_left u.2.2 _
      _ = (u.1.1 + 1) * n := by rw [Nat.succ_mul]
      _ ≤ p * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt u.1.2)⟩

theorem decode_encodeMultipartiteVertex {p n : ℕ} (hn : 0 < n) (u : Fin p × Fin n) :
    decodeMultipartiteVertex hn (encodeMultipartiteVertex u) = u := by
  apply Prod.ext
  · ext
    dsimp [decodeMultipartiteVertex, encodeMultipartiteVertex]
    rw [Nat.mul_comm u.1.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt u.2.2, Nat.add_zero]
  · ext
    dsimp [decodeMultipartiteVertex, encodeMultipartiteVertex]
    rw [Nat.mul_comm u.1.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2.2]

theorem encodeMultipartiteVertex_part {p n : ℕ} (hn : 0 < n) (u : Fin p × Fin n) :
    (encodeMultipartiteVertex u).1 / n = u.1.1 := by
  have h := congrArg (fun x => x.1.1) (decode_encodeMultipartiteVertex hn u)
  simpa [decodeMultipartiteVertex] using h

/-- Per-row symmetry and common-neighbor check for row `a : Fin (p * n)` of a flat `(p * n) × (p * n)`
coloring matrix `mat`. -/
def validMultipartiteRowBool (p n k : ℕ)
    (mat : Fin (p * n) → Fin (p * n) → Fin k) (a : Fin (p * n)) : Bool :=
  (List.finRange (p * n)).all fun c =>
    Bool.and (decide (mat a c = mat c a))
      (if a.1 < c.1 then
        (List.finRange k).all fun col =>
          decide (((List.finRange (p * n)).countP fun b =>
            decide (b.1 / n ≠ a.1 / n ∧ b.1 / n ≠ c.1 / n ∧
              mat a b = col ∧ mat c b = col)) ≤ 1)
      else
        true)

/-- Check that a flat `(p * n) × (p * n)` coloring matrix `mat` is symmetric and has at most one
common neighbor in color `col` for every unordered pair of distinct vertices `a < c`. -/
def validMultipartiteMatrixBool (p n k : ℕ)
    (mat : Fin (p * n) → Fin (p * n) → Fin k) : Bool :=
  (List.finRange (p * n)).all (validMultipartiteRowBool p n k mat)

theorem validMultipartiteMatrixBool_of_rows {p n k : ℕ}
    (mat : Fin (p * n) → Fin (p * n) → Fin k)
    (hrows : ∀ a : Fin (p * n), validMultipartiteRowBool p n k mat a = true) :
    validMultipartiteMatrixBool p n k mat = true := by
  unfold validMultipartiteMatrixBool
  rw [List.all_eq_true]
  intro a _
  exact hrows a

private theorem countP_pos_of_mem {α : Type*} (pred : α → Bool) {x : α} (hx : pred x = true) :
    ∀ {l : List α}, x ∈ l → 1 ≤ l.countP pred := by
  intro l
  induction l
  · intro hmem
    exact False.elim (List.not_mem_nil hmem)
  · rename_i hd tl ih
    intro hmem
    rw [List.countP_cons]
    refine (List.mem_cons.mp hmem).elim (fun hhd => ?_) (fun htl => ?_)
    · subst hhd
      simp [hx]
    · exact Nat.le_add_right_of_le (ih htl)

private theorem countP_ge_two_of_distinct_mem {α : Type*} (pred : α → Bool) {x y : α}
    (hxy : x ≠ y) (hx : pred x = true) (hy : pred y = true) :
    ∀ {l : List α}, x ∈ l → y ∈ l → 2 ≤ l.countP pred := by
  intro l
  induction l
  · intro hmx _
    exact False.elim (List.not_mem_nil hmx)
  · rename_i hd tl ih
    intro hmx hmy
    rw [List.countP_cons]
    refine (List.mem_cons.mp hmx).elim (fun hxhd => ?_) (fun hxtl => ?_)
    · subst hxhd
      refine (List.mem_cons.mp hmy).elim (fun hyhd => ?_) (fun hytl => ?_)
      · exact absurd hyhd.symm hxy
      · have hpos := countP_pos_of_mem pred hy hytl
        simp only [hx, ↓reduceIte]
        exact Nat.succ_le_succ hpos
    · refine (List.mem_cons.mp hmy).elim (fun hyhd => ?_) (fun hytl => ?_)
      · subst hyhd
        have hpos := countP_pos_of_mem pred hx hxtl
        simp only [hy, ↓reduceIte]
        exact Nat.succ_le_succ hpos
      · exact Nat.le_add_right_of_le (ih hxtl hytl)

/-- Soundness of `validMultipartiteMatrixBool`: a verified `(p * n) × (p * n)` coloring matrix
certifies `¬ MultipartiteQuadrilateralRamseyUpper p k n`. -/
theorem not_multipartiteQuadrilateralRamseyUpper_of_validMatrix
    {p n k : ℕ} (hn : 0 < n) (mat : Fin (p * n) → Fin (p * n) → Fin k)
    (hvalid : validMultipartiteMatrixBool p n k mat = true) :
    ¬ MultipartiteQuadrilateralRamseyUpper p k n := by
  intro hram
  have hsymm_flat : ∀ x y : Fin (p * n), mat x y = mat y x := by
    intro x y
    unfold validMultipartiteMatrixBool validMultipartiteRowBool at hvalid
    rw [List.all_eq_true] at hvalid
    have hx := hvalid x (List.mem_finRange x)
    rw [List.all_eq_true] at hx
    have hxy := hx y (List.mem_finRange y)
    rw [Bool.and_eq_true, decide_eq_true_eq] at hxy
    exact hxy.1
  let f : (Fin p × Fin n) → (Fin p × Fin n) → Fin k :=
    fun u v => mat (encodeMultipartiteVertex u) (encodeMultipartiteVertex v)
  have hf_symm : ∀ u v, f u v = f v u := fun _ _ => hsymm_flat _ _
  rcases hram.2 (coloringOfSymm f hf_symm) with ⟨col, hq⟩
  rw [hasQuadrilateral_iff] at hq
  rcases hq with ⟨u, v, w, z, huw, hvz, huv, hvw, hwz, hzu⟩
  let eu := encodeMultipartiteVertex u
  let ev := encodeMultipartiteVertex v
  let ew := encodeMultipartiteVertex w
  let ez := encodeMultipartiteVertex z
  have henj : Function.Injective (@encodeMultipartiteVertex p n) := fun x y hxy => by
    rw [← decode_encodeMultipartiteVertex hn x, ← decode_encodeMultipartiteVertex hn y, hxy]
  have heuw : eu ≠ ew := fun h => huw (henj h)
  have hevz : ev ≠ ez := fun h => hvz (henj h)
  have check_pair : ∀ x y : Fin (p * n), x.1 < y.1 →
      (x.1 / n ≠ ev.1 / n ∧ y.1 / n ≠ ev.1 / n ∧ mat x ev = col ∧ mat y ev = col) →
      (x.1 / n ≠ ez.1 / n ∧ y.1 / n ≠ ez.1 / n ∧ mat x ez = col ∧ mat y ez = col) → False := by
    intro x y hlt hv_ok hz_ok
    unfold validMultipartiteMatrixBool validMultipartiteRowBool at hvalid
    rw [List.all_eq_true] at hvalid
    have hx := hvalid x (List.mem_finRange x)
    rw [List.all_eq_true] at hx
    have hxy := hx y (List.mem_finRange y)
    rw [Bool.and_eq_true] at hxy
    have hlt_if := hxy.2
    simp only [hlt, ↓reduceIte, List.all_eq_true] at hlt_if
    have hcol := hlt_if col (List.mem_finRange col)
    rw [decide_eq_true_eq] at hcol
    let pred : Fin (p * n) → Bool := fun b =>
      decide (b.1 / n ≠ x.1 / n ∧ b.1 / n ≠ y.1 / n ∧ mat x b = col ∧ mat y b = col)
    change (List.finRange (p * n)).countP pred ≤ 1 at hcol
    have hpv : pred ev = true :=
      decide_eq_true ⟨hv_ok.1.symm, hv_ok.2.1.symm, hv_ok.2.2.1, hv_ok.2.2.2⟩
    have hpz : pred ez = true :=
      decide_eq_true ⟨hz_ok.1.symm, hz_ok.2.1.symm, hz_ok.2.2.1, hz_ok.2.2.2⟩
    have hge := countP_ge_two_of_distinct_mem pred hevz hpv hpz
      (List.mem_finRange ev) (List.mem_finRange ez)
    exact absurd (Nat.le_trans hge hcol) (by decide)
  have hpart_uv : eu.1 / n ≠ ev.1 / n := by
    rw [encodeMultipartiteVertex_part hn, encodeMultipartiteVertex_part hn]
    exact Fin.val_ne_of_ne huv.1
  have hpart_wv : ew.1 / n ≠ ev.1 / n := by
    rw [encodeMultipartiteVertex_part hn, encodeMultipartiteVertex_part hn]
    exact Fin.val_ne_of_ne hvw.1.symm
  have hpart_uz : eu.1 / n ≠ ez.1 / n := by
    rw [encodeMultipartiteVertex_part hn, encodeMultipartiteVertex_part hn]
    exact Fin.val_ne_of_ne hzu.1.symm
  have hpart_wz : ew.1 / n ≠ ez.1 / n := by
    rw [encodeMultipartiteVertex_part hn, encodeMultipartiteVertex_part hn]
    exact Fin.val_ne_of_ne hwz.1
  have hmat_uv : mat eu ev = col := huv.2
  have hmat_wv : mat ew ev = col := by rw [hsymm_flat]; exact hvw.2
  have hmat_uz : mat eu ez = col := by rw [hsymm_flat]; exact hzu.2
  have hmat_wz : mat ew ez = col := hwz.2
  refine (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne heuw)).elim (fun hlt => ?_) (fun hgt => ?_)
  · exact check_pair eu ew hlt
      ⟨hpart_uv, hpart_wv, hmat_uv, hmat_wv⟩
      ⟨hpart_uz, hpart_wz, hmat_uz, hmat_wz⟩
  · exact check_pair ew eu hgt
      ⟨hpart_wv, hpart_uv, hmat_wv, hmat_uv⟩
      ⟨hpart_wz, hpart_uz, hmat_wz, hmat_uz⟩

end TruthMines.MultipartiteQuadrilateralRamsey
