module

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Set.Card
public import TruthMines.Results.RotasBasisConjecture.Defs

/-!
# The Rank-3 2x2 Splice Theorem and All-Length Circulant Rota Decompositions

This module proves two core matroid-theoretic results for arbitrary rank-3 matroids `M : Matroid α`
(without any representability or ground-set finiteness assumption):

1. **Chan's Rank-3 Rota Basis Theorem** (`chan_rank3_rotas_basis`): Lean 4 re-proof of Chan's
   known 1995 rank-3 matroid theorem (*Discrete Math.* 146, 299–302) serving as the `m = 3` base
   case for our all-length circulant splice.
2. **The Rank-3 Two-by-Two Splice Theorem** (`rank3_2x2_splice`): given independent
   pairs `{b₁, b₂}` and `{c₀, c₁}`, bases `{c₀, b₁, z}` and `{u, c₁, b₂}`, and an arbitrary
   new basis `D = {d₀, d₁, d₂}` of `M`, there always exist `(m₁, m₂) ∈ {(b₁, b₂), (b₂, b₁)}`,
   `(q₀, q₁) ∈ {(c₀, c₁), (c₁, c₀)}`, and a permutation `σ ∈ S₃` of `D` such that
   `{d_{σ 0}, m₁, z}`, `{q₀, d_{σ 1}, m₂}`, and `{u, q₁, d_{σ 2}}` are all bases of `M`.

Because `rank3_2x2_splice` leaves the outer elements `b₀` and `c₂` fixed when splicing
`D` between adjacent rows `(b₀, b₁, b₂)` and `(c₀, c₁, c₂)` of a circulant basis chain, one-step
induction yields our **All-Length Circulant Rank-3 Rectangular Rota Decomposition**
(`circulant_rank3_rectangular_rota : ∀ n : ℕ, HasCirculantBandDecomposition M 3 n`). Here `m = 1`
(`n = 0`) and `m = 2` (`n = 1`, via `2 × 3` symmetric basis exchange) are degenerate cyclic
wrap-around base cases where each `3`-element window revisits a row, `m = 3` (`n = 2`) is Chan's
1995 `3 × 3` theorem (`chan_rank3_rotas_basis`), and `m = n + 1 ≥ 4` (`n ≥ 3`) gives `m`
distinct-row circulant `3`-band bases—settling the small rectangular lengths `m ∈ {4, 5, 6}` below
Ponomarenko's non-cyclic jump-system bound `m > C(3 + 1, 2) = 6` (*Houston J. Math.* 30 (2004),
27–33) and providing the exact circulant `3`-band indexing across all `m ≥ 3` required to glue
rank-`3` flag quotients (whereas Kotlar & Ziv, *J. Graph Theory* 73 (2013), 296–304 and
*SIAM J. Discrete Math.* 27 (2013), 1274–1286 partition general rank-`r` bases into non-circulant
transversals of smaller sizes or require wider multi-set thresholds).
-/

public section

namespace TruthMines.Results.RotasBasisConjecture

/-! ## Section 1: First-Order Rank-3 Line and Parallelism Calculus on `Matroid α` -/

/-- Three pairwise distinct elements forming a base of `M`. -/
def IsBaseTriple {α : Type*} (M : Matroid α) (x y z : α) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ M.IsBase ({x, y, z} : Set α)

/-- Two distinct elements forming an independent pair of `M`. -/
def NonPar {α : Type*} (M : Matroid α) (x y : α) : Prop :=
  x ≠ y ∧ M.Indep ({x, y} : Set α)

/-- Parallelism relation on nonloop elements of `M`. -/
def Par {α : Type*} (M : Matroid α) (x y : α) : Prop :=
  M.Indep ({x} : Set α) ∧ M.Indep ({y} : Set α) ∧ ¬NonPar M x y

lemma ncard_triple_eq {α : Type*} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Set α).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]),
      Set.ncard_insert_of_notMem (by simp [hyz]), Set.ncard_singleton]

lemma ncard_pair_eq {α : Type*} {x y : α} (hxy : x ≠ y) :
    ({x, y} : Set α).ncard = 2 := by
  rw [Set.ncard_insert_of_notMem (by simp [hxy]), Set.ncard_singleton]

lemma isBase_finite_and_ncard_three {α : Type*} {M : Matroid α} {a b c : α}
    (h0 : IsBaseTriple M a b c) {B : Set α} (hB : M.IsBase B) :
    B.Finite ∧ B.ncard = 3 := by
  rcases h0 with ⟨hab, hac, hbc, hB0⟩
  have hfin0 : ({a, b, c} : Set α).Finite := by simp
  have hfinB : B.Finite := hB0.finite_of_finite hfin0 hB
  have hcard : B.ncard = ({a, b, c} : Set α).ncard := hB.ncard_eq_ncard_of_isBase hB0
  rw [ncard_triple_eq hab hac hbc] at hcard
  exact ⟨hfinB, hcard⟩

lemma isBaseTriple_of_indep {α : Type*} {M : Matroid α} {a b c x y z : α}
    (h0 : IsBaseTriple M a b c) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hI : M.Indep ({x, y, z} : Set α)) : IsBaseTriple M x y z := by
  obtain ⟨B, hB, hsub⟩ := hI.exists_isBase_superset
  obtain ⟨hfinB, hcardB⟩ := isBase_finite_and_ncard_three h0 hB
  have heq : ({x, y, z} : Set α) = B :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcardB, ncard_triple_eq hxy hxz hyz]) hfinB
  exact ⟨hxy, hxz, hyz, heq ▸ hB⟩

lemma not_isBase_singleton {α : Type*} {M : Matroid α} {a b c x : α}
    (h0 : IsBaseTriple M a b c) : ¬M.IsBase ({x} : Set α) := by
  intro hB
  have h := (isBase_finite_and_ncard_three h0 hB).2
  rw [Set.ncard_singleton] at h
  omega

lemma not_isBase_pair {α : Type*} {M : Matroid α} {a b c x y : α}
    (h0 : IsBaseTriple M a b c) (hxy : x ≠ y) : ¬M.IsBase ({x, y} : Set α) := by
  intro hB
  have h := (isBase_finite_and_ncard_three h0 hB).2
  rw [ncard_pair_eq hxy] at h
  omega

lemma isBaseTriple_perm {α : Type*} {M : Matroid α} {x y z : α}
    (h : IsBaseTriple M x y z) :
    IsBaseTriple M x z y ∧ IsBaseTriple M y x z ∧ IsBaseTriple M y z x ∧
    IsBaseTriple M z x y ∧ IsBaseTriple M z y x := by
  rcases h with ⟨hxy, hxz, hyz, hB⟩
  have h132 : ({x, z, y} : Set α) = {x, y, z} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h213 : ({y, x, z} : Set α) = {x, y, z} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h231 : ({y, z, x} : Set α) = {x, y, z} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h312 : ({z, x, y} : Set α) = {x, y, z} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h321 : ({z, y, x} : Set α) = {x, y, z} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact ⟨⟨hxz, hxy, hyz.symm, h132 ▸ hB⟩,
         ⟨hxy.symm, hyz, hxz, h213 ▸ hB⟩,
         ⟨hyz, hxy.symm, hxz.symm, h231 ▸ hB⟩,
         ⟨hxz.symm, hyz.symm, hxy, h312 ▸ hB⟩,
         ⟨hyz.symm, hxz.symm, hxy.symm, h321 ▸ hB⟩⟩

lemma nonPar_symm {α : Type*} {M : Matroid α} {x y : α} (h : NonPar M x y) : NonPar M y x := by
  have hset : ({y, x} : Set α) = {x, y} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact ⟨h.1.symm, hset ▸ h.2⟩

lemma par_symm {α : Type*} {M : Matroid α} {x y : α} (h : Par M x y) : Par M y x :=
  ⟨h.2.1, h.1, fun hnp => h.2.2 (nonPar_symm hnp)⟩

lemma indep_singleton_of_nonPar {α : Type*} {M : Matroid α} {x y : α}
    (h : NonPar M x y) : M.Indep ({x} : Set α) ∧ M.Indep ({y} : Set α) :=
  ⟨h.2.subset (by intro t ht; simp at ht ⊢; left; exact ht),
   h.2.subset (by intro t ht; simp at ht ⊢; right; exact ht)⟩

lemma indep_singleton_of_isBaseTriple {α : Type*} {M : Matroid α} {x y z : α}
    (h : IsBaseTriple M x y z) :
    M.Indep ({x} : Set α) ∧ M.Indep ({y} : Set α) ∧ M.Indep ({z} : Set α) := by
  have hI := h.2.2.2.indep
  exact ⟨hI.subset (by intro t ht; simp at ht ⊢; left; exact ht),
         hI.subset (by intro t ht; simp at ht ⊢; right; left; exact ht),
         hI.subset (by intro t ht; simp at ht ⊢; right; right; exact ht)⟩

lemma nonPar_of_isBaseTriple {α : Type*} {M : Matroid α} {x y z : α}
    (h : IsBaseTriple M x y z) : NonPar M x y :=
  ⟨h.1, h.2.2.2.indep.subset (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)⟩

lemma par_not_isBaseTriple {α : Type*} {M : Matroid α} {x y z : α}
    (hp : Par M x y) : ¬IsBaseTriple M x y z :=
  fun hB => hp.2.2 (nonPar_of_isBaseTriple hB)

lemma isBaseTriple_congr_par {α : Type*} {M : Matroid α} {x x' y z : α}
    (hB : IsBaseTriple M x y z) (hp : Par M x x') : IsBaseTriple M x' y z := by
  rcases hB with ⟨hxy, hxz, hyz, hBase⟩
  have h0 : IsBaseTriple M x y z := ⟨hxy, hxz, hyz, hBase⟩
  rcases hp with ⟨_, hx'I, hnotNP⟩
  obtain ⟨e₁, he₁mem, he₁I⟩ := hx'I.exists_insert_of_not_isBase (not_isBase_singleton h0) hBase
  rcases he₁mem with ⟨he₁B, he₁ne⟩
  have he₁ne' : e₁ ≠ x' := by simpa using he₁ne
  have he₁_not_x : e₁ ≠ x := by
    intro h_eq; subst h_eq
    exact hnotNP ⟨he₁ne', he₁I⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁B
  rcases he₁B with rfl | rfl | rfl
  · exact (he₁_not_x rfl).elim
  · obtain ⟨e₂, he₂mem, he₂I⟩ :=
      he₁I.exists_insert_of_not_isBase (not_isBase_pair h0 he₁ne') hBase
    rcases he₂mem with ⟨he₂B, he₂not⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at he₂B he₂not
    rcases he₂B with rfl | rfl | rfl
    · apply (hnotNP ⟨he₂not.2, ?_⟩).elim
      exact he₂I.subset (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
    · exact (he₂not.1 rfl).elim
    · have hset : ({x', e₁, e₂} : Set α) = insert e₂ (insert e₁ ({x'} : Set α)) := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact isBaseTriple_of_indep h0 he₁ne'.symm (Ne.symm he₂not.2) hyz (hset ▸ he₂I)
  · obtain ⟨e₂, he₂mem, he₂I⟩ :=
      he₁I.exists_insert_of_not_isBase (not_isBase_pair h0 he₁ne') hBase
    rcases he₂mem with ⟨he₂B, he₂not⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at he₂B he₂not
    rcases he₂B with rfl | rfl | rfl
    · apply (hnotNP ⟨he₂not.2, ?_⟩).elim
      exact he₂I.subset (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
    · have hset : ({x', e₂, e₁} : Set α) = insert e₂ (insert e₁ ({x'} : Set α)) := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact isBaseTriple_of_indep h0 (Ne.symm he₂not.2) he₁ne'.symm hyz (hset ▸ he₂I)
    · exact (he₂not.1 rfl).elim

lemma par_trans {α : Type*} {M : Matroid α} {a b c x y z : α}
    (h0 : IsBaseTriple M a b c) (hxy : Par M x y) (hyz : Par M y z) : Par M x z := by
  refine ⟨hxy.1, hyz.2.1, ?_⟩
  rintro ⟨hxz_ne, hxzI⟩
  obtain ⟨e, hemem, heI⟩ := hxzI.exists_insert_of_not_isBase (not_isBase_pair h0 hxz_ne) h0.2.2.2
  rcases hemem with ⟨_, henot⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at henot
  have hset : ({x, z, e} : Set α) = insert e ({x, z} : Set α) := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hBxz : IsBaseTriple M x z e :=
    isBaseTriple_of_indep h0 hxz_ne (Ne.symm henot.1) (Ne.symm henot.2) (hset ▸ heI)
  have hByz : IsBaseTriple M y z e := isBaseTriple_congr_par hBxz hxy
  exact hyz.2.2 (nonPar_of_isBaseTriple hByz)

lemma isBaseTriple_line_uniq {α : Type*} {M : Matroid α} {a0 b0 c0 x y a w : α}
    (h0 : IsBaseTriple M a0 b0 c0)
    (hxy : NonPar M x y) (hnot : ¬IsBaseTriple M x y a) (hxa : NonPar M x a)
    (hxyw : IsBaseTriple M x y w) : IsBaseTriple M x a w := by
  obtain ⟨e, hemem, heI⟩ := hxa.2.exists_insert_of_not_isBase (not_isBase_pair h0 hxa.1) hxyw.2.2.2
  rcases hemem with ⟨heB, henot⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at heB henot
  have hset : ({x, a, e} : Set α) = insert e ({x, a} : Set α) := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hBxae : IsBaseTriple M x a e :=
    isBaseTriple_of_indep h0 hxa.1 (Ne.symm henot.1) (Ne.symm henot.2) (hset ▸ heI)
  rcases heB with rfl | rfl | rfl
  · exact (henot.1 rfl).elim
  · exact (hnot (isBaseTriple_perm hBxae).1).elim
  · exact hBxae

lemma exists_isBaseTriple_of_nonPar {α : Type*} {M : Matroid α} {d0 d1 d2 x y : α}
    (hd : IsBaseTriple M d0 d1 d2) (hxy : NonPar M x y) :
    IsBaseTriple M d0 x y ∨ IsBaseTriple M d1 x y ∨ IsBaseTriple M d2 x y := by
  obtain ⟨e, hemem, heI⟩ := hxy.2.exists_insert_of_not_isBase (not_isBase_pair hd hxy.1) hd.2.2.2
  rcases hemem with ⟨heB, henot⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at heB henot
  have hBe : IsBaseTriple M e x y := isBaseTriple_of_indep hd henot.1 henot.2 hxy.1 heI
  rcases heB with rfl | rfl | rfl
  · exact Or.inl hBe
  · exact Or.inr (Or.inl hBe)
  · exact Or.inr (Or.inr hBe)

/-! ## Section 2: Pure-Kernel Radix-32 Hinted-RUP Refutation Soundness -/

section HintedRUP

abbrev ClauseDB := List (List (List Int))

def dbLookup (db : ClauseDB) (idx : Nat) : Option (List Int) :=
  match db[idx / 32]? with
  | none => none
  | some blk => blk[idx % 32]?

def dbPush : ClauseDB → List Int → ClauseDB
  | [], cl => [[cl]]
  | [blk], cl =>
    if blk.length < 32 then [blk ++ [cl]]
    else [blk, [cl]]
  | hd :: tl, cl => hd :: dbPush tl cl

def evalLit (env : Nat → Bool) (l : Int) : Bool :=
  if l > 0 then env l.natAbs
  else if l < 0 then !(env l.natAbs)
  else false

def evalClause (env : Nat → Bool) (cl : List Int) : Bool :=
  cl.any (evalLit env)

def DBAllTrue (env : Nat → Bool) (db : ClauseDB) : Prop :=
  ∀ blk ∈ db, ∀ cl ∈ blk, evalClause env cl = true

private lemma evalClause_of_dbLookup {env : Nat → Bool} {db : ClauseDB}
    (hdb : DBAllTrue env db) {idx : Nat} {cl : List Int}
    (hlook : dbLookup db idx = some cl) : evalClause env cl = true := by
  unfold dbLookup at hlook
  cases h1 : db[idx / 32]? with
  | none => simp [h1] at hlook
  | some blk =>
    rw [h1] at hlook
    exact hdb blk (List.mem_of_getElem? h1) cl (List.mem_of_getElem? hlook)

private lemma dbAllTrue_dbPush {env : Nat → Bool} (db : ClauseDB) (newCl : List Int)
    (hdb : DBAllTrue env db) (hnew : evalClause env newCl = true) :
    DBAllTrue env (dbPush db newCl) := by
  induction db with
  | nil =>
    intro b hb cl hcl
    simp only [dbPush, List.mem_singleton] at hb
    subst hb
    simp only [List.mem_singleton] at hcl
    subst hcl
    exact hnew
  | cons hd tl ih =>
    cases tl with
    | nil =>
      unfold dbPush
      split_ifs with hlen
      · intro b hb cl hcl
        simp only [List.mem_singleton] at hb
        rw [hb, List.mem_append, List.mem_singleton] at hcl
        rcases hcl with hcl | rfl
        · exact hdb hd (List.mem_singleton_self _) cl hcl
        · exact hnew
      · intro b hb cl hcl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hb | hb
        · rw [hb] at hcl
          exact hdb hd (List.mem_singleton_self _) cl hcl
        · rw [hb, List.mem_singleton] at hcl
          rw [hcl]
          exact hnew
    | cons b2 rest =>
      intro b hb cl hcl
      change b ∈ hd :: dbPush (b2 :: rest) newCl at hb
      rw [List.mem_cons] at hb
      rcases hb with hb_eq | hb_tl
      · rw [hb_eq] at hcl
        exact hdb hd (List.mem_cons_self ..) cl hcl
      · have htl : DBAllTrue env (b2 :: rest) :=
          fun b' hb' => hdb b' (List.mem_cons_of_mem hd hb')
        exact ih htl b hb_tl cl hcl

def isFalsLit (posFals negFals : Nat) (l : Int) : Bool :=
  if l > 0 then posFals.testBit l.natAbs
  else if l < 0 then negFals.testBit l.natAbs
  else true

def addFalsLit (posFals negFals : Nat) (l : Int) : Nat × Nat :=
  if l > 0 then (posFals ||| (2 ^ l.natAbs), negFals)
  else if l < 0 then (posFals, negFals ||| (2 ^ l.natAbs))
  else (posFals, negFals)

def addFalsClause (cl : List Int) : Nat × Nat :=
  cl.foldl (fun acc l => addFalsLit acc.1 acc.2 l) (0, 0)

def MaskSound (env : Nat → Bool) (posFals negFals : Nat) : Prop :=
  ∀ k : Nat, (posFals.testBit k = true → env k = false) ∧
             (negFals.testBit k = true → env k = true)

private lemma evalLit_eq_false_of_isFalsLit {env : Nat → Bool} {posFals negFals : Nat}
    (hms : MaskSound env posFals negFals) {l : Int}
    (hf : isFalsLit posFals negFals l = true) :
    evalLit env l = false := by
  unfold isFalsLit evalLit at *
  split_ifs at hf ⊢ with h1 h2
  · exact (hms l.natAbs).1 hf
  · simp [(hms l.natAbs).2 hf]
  · rfl

private lemma maskSound_addFalsLit {env : Nat → Bool} {posFals negFals : Nat}
    (hms : MaskSound env posFals negFals) {l : Int}
    (hl : evalLit env l = false) :
    let p := addFalsLit posFals negFals l
    MaskSound env p.1 p.2 := by
  dsimp only [addFalsLit]
  unfold evalLit at hl
  split_ifs at hl ⊢ with h1 h2
  · intro k
    refine ⟨?_, (hms k).2⟩
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
    rintro (hk | rfl)
    · exact (hms k).1 hk
    · exact hl
  · intro k
    refine ⟨(hms k).1, ?_⟩
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
    rintro (hk | rfl)
    · exact (hms k).2 hk
    · simpa using hl
  · exact hms

private lemma maskSound_addFalsClause {env : Nat → Bool} {cl : List Int}
    (hcl : evalClause env cl = false) :
    let p := addFalsClause cl
    MaskSound env p.1 p.2 := by
  unfold addFalsClause
  have hzero : MaskSound env 0 0 := fun _ => by simp
  have hgo : ∀ (xs : List Int) (p n : Nat),
      MaskSound env p n →
      (∀ l ∈ xs, evalLit env l = false) →
      let r := xs.foldl (fun acc l => addFalsLit acc.1 acc.2 l) (p, n)
      MaskSound env r.1 r.2 := by
    intro xs
    induction xs with
    | nil => intro p n h _; exact h
    | cons x rest ih =>
      intro p n h hall
      exact ih _ _ (maskSound_addFalsLit h (hall x (List.mem_cons_self ..)))
        (fun l hl => hall l (List.mem_cons_of_mem x hl))
  apply hgo cl 0 0 hzero
  intro l hl
  unfold evalClause at hcl
  rw [List.any_eq_false] at hcl
  simpa using hcl l hl

def verifyChain (db : ClauseDB) (posFals negFals : Nat) : List (Nat × Int) → Bool
  | [] => false
  | (idx, u) :: rest =>
    match dbLookup db idx with
    | none => false
    | some cl =>
      if u == 0 then
        cl.all (isFalsLit posFals negFals)
      else if cl.all (fun l => (l == u) || isFalsLit posFals negFals l) then
        let (p', n') := addFalsLit posFals negFals (-u)
        verifyChain db p' n' rest
      else
        false

private lemma evalLit_neg_eq_false {env : Nat → Bool} {u : Int} (hu0 : u ≠ 0)
    (hut : evalLit env u = true) : evalLit env (-u) = false := by
  unfold evalLit at hut ⊢
  by_cases hpos : u > 0
  · have hneg : ¬(-u > 0) := by omega
    have hlt : -u < 0 := by omega
    rw [(ite_eq_left_iff.mpr (fun h => absurd hpos h))] at hut
    rw [(ite_eq_right_iff.mpr (fun h => (hneg h).elim)), (ite_eq_left_iff.mpr (fun h => absurd hlt h)),
        Int.natAbs_neg, hut]
    rfl
  · have hlt : u < 0 := by omega
    have hpos2 : -u > 0 := by omega
    rw [(ite_eq_right_iff.mpr (fun h => (hpos h).elim)), (ite_eq_left_iff.mpr (fun h => absurd hlt h))] at hut
    rw [(ite_eq_left_iff.mpr (fun h => absurd hpos2 h)), Int.natAbs_neg]
    simpa using hut

private lemma verifyChain_sound {env : Nat → Bool} {db : ClauseDB}
    (hdb : DBAllTrue env db) :
    ∀ (chain : List (Nat × Int)) (posFals negFals : Nat),
      MaskSound env posFals negFals →
      verifyChain db posFals negFals chain = true → False := by
  intro chain
  induction chain with
  | nil => simp [verifyChain]
  | cons step rest ih =>
    rcases step with ⟨idx, u⟩
    intro posFals negFals hms hv
    unfold verifyChain at hv
    cases hget : dbLookup db idx with
    | none => simp [hget] at hv
    | some cl =>
      simp only [hget] at hv
      have hcl_true : evalClause env cl = true := evalClause_of_dbLookup hdb hget
      by_cases hu0 : u = 0
      · subst hu0
        simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hv
        unfold evalClause at hcl_true
        rw [List.any_eq_true] at hcl_true
        rcases hcl_true with ⟨l, hl, hlt⟩
        rw [evalLit_eq_false_of_isFalsLit hms (hv l hl)] at hlt
        cases hlt
      · have hu_beq : (u == 0) = false := beq_false_of_ne hu0
        simp only [hu_beq, Bool.false_eq_true, ↓reduceIte] at hv
        split_ifs at hv with hall
        rw [List.all_eq_true] at hall
        have hu_true : evalLit env u = true := by
          unfold evalClause at hcl_true
          rw [List.any_eq_true] at hcl_true
          rcases hcl_true with ⟨l, hl, hlt⟩
          have hlu := hall l hl
          rw [Bool.or_eq_true, beq_iff_eq] at hlu
          rcases hlu with rfl | hfl
          · exact hlt
          · rw [evalLit_eq_false_of_isFalsLit hms hfl] at hlt
            cases hlt
        have hms' := maskSound_addFalsLit hms (evalLit_neg_eq_false hu0 hu_true)
        exact ih _ _ hms' hv

def pushBatch : ClauseDB → List (List Int × List (Nat × Int)) → ClauseDB
  | db, [] => db
  | db, (newCl, _) :: rest => pushBatch (dbPush db newCl) rest

def verifyRUPBatch (db : ClauseDB) : List (List Int × List (Nat × Int)) → Bool
  | [] => true
  | (newCl, chain) :: rest =>
    let (p0, n0) := addFalsClause newCl
    if verifyChain db p0 n0 chain then
      verifyRUPBatch (dbPush db newCl) rest
    else false

theorem verifyRUPBatch_sound {env : Nat → Bool} :
    ∀ (steps : List (List Int × List (Nat × Int))) (db : ClauseDB),
      DBAllTrue env db →
      verifyRUPBatch db steps = true →
      DBAllTrue env (pushBatch db steps) := by
  intro steps
  induction steps with
  | nil => intro db hdb _; exact hdb
  | cons hd tl ih =>
    rcases hd with ⟨newCl, chain⟩
    intro db hdb hv
    unfold verifyRUPBatch at hv
    dsimp only at hv
    split_ifs at hv with hch
    have hnew_true : evalClause env newCl = true := by
      cases hval : evalClause env newCl with
      | true => rfl
      | false =>
        have hms := maskSound_addFalsClause hval
        exact (verifyChain_sound hdb chain _ _ hms hch).elim
    exact ih (dbPush db newCl) (dbAllTrue_dbPush db newCl hdb hnew_true) hv

def verifyRUPProof (db : ClauseDB) : List (List Int × List (Nat × Int)) → Bool
  | [] => false
  | (newCl, chain) :: rest =>
    let (p0, n0) := addFalsClause newCl
    if verifyChain db p0 n0 chain then
      if newCl.isEmpty then true
      else verifyRUPProof (dbPush db newCl) rest
    else false

theorem verifyRUPProof_sound {env : Nat → Bool} :
    ∀ (steps : List (List Int × List (Nat × Int))) (db : ClauseDB),
      DBAllTrue env db →
      verifyRUPProof db steps = true → False := by
  intro steps
  induction steps with
  | nil => simp [verifyRUPProof]
  | cons hd tl ih =>
    rcases hd with ⟨newCl, chain⟩
    intro db hdb hv
    unfold verifyRUPProof at hv
    dsimp only at hv
    split_ifs at hv with hch hemp
    · cases newCl with
      | nil =>
        have hms := maskSound_addFalsClause (env := env) (cl := []) rfl
        exact verifyChain_sound hdb chain _ _ hms hch
      | cons _ _ => simp at hemp
    · have hnew_true : evalClause env newCl = true := by
        cases hval : evalClause env newCl with
        | true => rfl
        | false =>
          have hms := maskSound_addFalsClause hval
          exact (verifyChain_sound hdb chain _ _ hms hch).elim
      exact ih (dbPush db newCl) (dbAllTrue_dbPush db newCl hdb hnew_true) hv

end HintedRUP

/-! ## Section 3: Nine-Element Matroid Environment and First-Order Axiom Bridge -/

section Bridge9

def parVar (i j : Fin 9) : Nat :=
  let a := min i.1 j.1
  let b := max i.1 j.1
  1 + b * (b + 1) / 2 + a

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let x1 := min a b
  let y1 := max a b
  let x2 := min x1 c
  let z1 := max x1 c
  let y2 := min y1 z1
  let z2 := max y1 z1
  (x2, y2, z2)

def basVar (i j k : Fin 9) : Nat :=
  let t := sort3 i.1 j.1 k.1
  46 + t.2.2 * (t.2.2 + 1) * (t.2.2 + 2) / 6 + t.2.1 * (t.2.1 + 1) / 2 + t.1

private def parDecodeGrid : List (List (Fin 9 × Fin 9)) :=
[
  [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (1, 3), (2, 3), (3, 3), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4)],
  [(0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (5, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (6, 6), (0, 7), (1, 7)],
  [(2, 7), (3, 7), (4, 7), (5, 7), (6, 7), (7, 7), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8), (8, 8)]
]

private def basDecodeGrid : List (List (Fin 9 × Fin 9 × Fin 9)) :=
[
  [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1), (0, 0, 2), (0, 1, 2), (1, 1, 2), (0, 2, 2), (1, 2, 2), (2, 2, 2), (0, 0, 3), (0, 1, 3), (1, 1, 3), (0, 2, 3), (1, 2, 3)],
  [(2, 2, 3), (0, 3, 3), (1, 3, 3), (2, 3, 3), (3, 3, 3), (0, 0, 4), (0, 1, 4), (1, 1, 4), (0, 2, 4), (1, 2, 4), (2, 2, 4), (0, 3, 4), (1, 3, 4), (2, 3, 4), (3, 3, 4)],
  [(0, 4, 4), (1, 4, 4), (2, 4, 4), (3, 4, 4), (4, 4, 4), (0, 0, 5), (0, 1, 5), (1, 1, 5), (0, 2, 5), (1, 2, 5), (2, 2, 5), (0, 3, 5), (1, 3, 5), (2, 3, 5), (3, 3, 5)],
  [(0, 4, 5), (1, 4, 5), (2, 4, 5), (3, 4, 5), (4, 4, 5), (0, 5, 5), (1, 5, 5), (2, 5, 5), (3, 5, 5), (4, 5, 5), (5, 5, 5), (0, 0, 6), (0, 1, 6), (1, 1, 6), (0, 2, 6)],
  [(1, 2, 6), (2, 2, 6), (0, 3, 6), (1, 3, 6), (2, 3, 6), (3, 3, 6), (0, 4, 6), (1, 4, 6), (2, 4, 6), (3, 4, 6), (4, 4, 6), (0, 5, 6), (1, 5, 6), (2, 5, 6), (3, 5, 6)],
  [(4, 5, 6), (5, 5, 6), (0, 6, 6), (1, 6, 6), (2, 6, 6), (3, 6, 6), (4, 6, 6), (5, 6, 6), (6, 6, 6), (0, 0, 7), (0, 1, 7), (1, 1, 7), (0, 2, 7), (1, 2, 7), (2, 2, 7)],
  [(0, 3, 7), (1, 3, 7), (2, 3, 7), (3, 3, 7), (0, 4, 7), (1, 4, 7), (2, 4, 7), (3, 4, 7), (4, 4, 7), (0, 5, 7), (1, 5, 7), (2, 5, 7), (3, 5, 7), (4, 5, 7), (5, 5, 7)],
  [(0, 6, 7), (1, 6, 7), (2, 6, 7), (3, 6, 7), (4, 6, 7), (5, 6, 7), (6, 6, 7), (0, 7, 7), (1, 7, 7), (2, 7, 7), (3, 7, 7), (4, 7, 7), (5, 7, 7), (6, 7, 7), (7, 7, 7)],
  [(0, 0, 8), (0, 1, 8), (1, 1, 8), (0, 2, 8), (1, 2, 8), (2, 2, 8), (0, 3, 8), (1, 3, 8), (2, 3, 8), (3, 3, 8), (0, 4, 8), (1, 4, 8), (2, 4, 8), (3, 4, 8), (4, 4, 8)],
  [(0, 5, 8), (1, 5, 8), (2, 5, 8), (3, 5, 8), (4, 5, 8), (5, 5, 8), (0, 6, 8), (1, 6, 8), (2, 6, 8), (3, 6, 8), (4, 6, 8), (5, 6, 8), (6, 6, 8), (0, 7, 8), (1, 7, 8)],
  [(2, 7, 8), (3, 7, 8), (4, 7, 8), (5, 7, 8), (6, 7, 8), (7, 7, 8), (0, 8, 8), (1, 8, 8), (2, 8, 8), (3, 8, 8), (4, 8, 8), (5, 8, 8), (6, 8, 8), (7, 8, 8), (8, 8, 8)]
]

def decodePar (v : Nat) : Fin 9 × Fin 9 :=
  let k := v - 1
  match parDecodeGrid[k / 15]? with
  | none => (0, 0)
  | some row => row.getD (k % 15) (0, 0)

def decodeBas (v : Nat) : Fin 9 × Fin 9 × Fin 9 :=
  let k := v - 46
  match basDecodeGrid[k / 15]? with
  | none => (0, 0, 0)
  | some row => row.getD (k % 15) (0, 0, 0)

private lemma parVar_bounds_and_decode :
    ∀ i j : Fin 9,
      1 ≤ parVar i j ∧ parVar i j ≤ 45 ∧
      (decodePar (parVar i j) = (i, j) ∨ decodePar (parVar i j) = (j, i)) := by
  decide

private lemma basVar_bounds_and_decode :
    ∀ i j k : Fin 9,
      46 ≤ basVar i j k ∧ basVar i j k ≤ 210 ∧
      (decodeBas (basVar i j k) = (i, (j, k)) ∨
       decodeBas (basVar i j k) = (i, (k, j)) ∨
       decodeBas (basVar i j k) = (j, (i, k)) ∨
       decodeBas (basVar i j k) = (j, (k, i)) ∨
       decodeBas (basVar i j k) = (k, (i, j)) ∨
       decodeBas (basVar i j k) = (k, (j, i))) := by
  decide

noncomputable def matroidEnv {α : Type*} (M : Matroid α) (x : Fin 9 → α) (v : Nat) : Bool :=
  open scoped Classical in
  if 1 ≤ v ∧ v ≤ 45 then
    let p := decodePar v
    decide (Par M (x p.1) (x p.2))
  else if 46 ≤ v ∧ v ≤ 210 then
    let t := decodeBas v
    decide (IsBaseTriple M (x t.1) (x t.2.1) (x t.2.2))
  else false

private lemma matroidEnv_parVar {α : Type*} (M : Matroid α) (x : Fin 9 → α) (i j : Fin 9) :
    matroidEnv M x (parVar i j) = true ↔ Par M (x i) (x j) := by
  classical
  obtain ⟨hlo, hhi, hdec⟩ := parVar_bounds_and_decode i j
  have hcond : 1 ≤ parVar i j ∧ parVar i j ≤ 45 := ⟨hlo, hhi⟩
  unfold matroidEnv
  rw [(ite_eq_left_iff.mpr (fun h => absurd hcond h))]
  dsimp only
  rw [decide_eq_true_eq]
  rcases hdec with h | h <;> rw [h]
  exact ⟨par_symm, par_symm⟩

private lemma matroidEnv_basVar {α : Type*} (M : Matroid α) (x : Fin 9 → α) (i j k : Fin 9) :
    matroidEnv M x (basVar i j k) = true ↔ IsBaseTriple M (x i) (x j) (x k) := by
  classical
  obtain ⟨hlo, hhi, hdec⟩ := basVar_bounds_and_decode i j k
  have hnot1 : ¬(1 ≤ basVar i j k ∧ basVar i j k ≤ 45) := by omega
  have hcond2 : 46 ≤ basVar i j k ∧ basVar i j k ≤ 210 := ⟨hlo, hhi⟩
  unfold matroidEnv
  rw [(ite_eq_right_iff.mpr (fun h => (hnot1 h).elim)), (ite_eq_left_iff.mpr (fun h => absurd hcond2 h))]
  dsimp only
  rw [decide_eq_true_eq]
  rcases hdec with h | h | h | h | h | h <;> rw [h]
  · exact ⟨fun hB => (isBaseTriple_perm hB).1, fun hB => (isBaseTriple_perm hB).1⟩
  · exact ⟨fun hB => (isBaseTriple_perm hB).2.1, fun hB => (isBaseTriple_perm hB).2.1⟩
  · exact ⟨fun hB => (isBaseTriple_perm hB).2.2.2.1, fun hB => (isBaseTriple_perm hB).2.2.1⟩
  · exact ⟨fun hB => (isBaseTriple_perm hB).2.2.1, fun hB => (isBaseTriple_perm hB).2.2.2.1⟩
  · exact ⟨fun hB => (isBaseTriple_perm hB).2.2.2.2, fun hB => (isBaseTriple_perm hB).2.2.2.2⟩

private lemma evalLit_pos_par {α : Type*} (M : Matroid α) (x : Fin 9 → α) (i j : Fin 9) :
    evalLit (matroidEnv M x) (parVar i j : Int) = true ↔ Par M (x i) (x j) := by
  have hpos : ((parVar i j : Nat) : Int) > 0 := by
    have := (parVar_bounds_and_decode i j).1; omega
  unfold evalLit
  rw [(ite_eq_left_iff.mpr (fun h => absurd hpos h)), Int.natAbs_natCast]
  exact matroidEnv_parVar M x i j

private lemma evalLit_neg_par {α : Type*} (M : Matroid α) (x : Fin 9 → α) (i j : Fin 9) :
    evalLit (matroidEnv M x) (-(parVar i j : Int)) = true ↔ ¬Par M (x i) (x j) := by
  have hpos : ((parVar i j : Nat) : Int) > 0 := by
    have := (parVar_bounds_and_decode i j).1; omega
  have hn1 : ¬(-((parVar i j : Nat) : Int) > 0) := by omega
  have hn2 : -((parVar i j : Nat) : Int) < 0 := by omega
  unfold evalLit
  rw [(ite_eq_right_iff.mpr (fun h => (hn1 h).elim)), (ite_eq_left_iff.mpr (fun h => absurd hn2 h)),
      Int.natAbs_neg, Int.natAbs_natCast, Bool.not_eq_true', ← Bool.not_eq_true,
      matroidEnv_parVar M x i j]

private lemma evalLit_pos_bas {α : Type*} (M : Matroid α) (x : Fin 9 → α) (i j k : Fin 9) :
    evalLit (matroidEnv M x) (basVar i j k : Int) = true ↔ IsBaseTriple M (x i) (x j) (x k) := by
  have hpos : ((basVar i j k : Nat) : Int) > 0 := by
    have := (basVar_bounds_and_decode i j k).1; omega
  unfold evalLit
  rw [(ite_eq_left_iff.mpr (fun h => absurd hpos h)), Int.natAbs_natCast]
  exact matroidEnv_basVar M x i j k

private lemma evalLit_neg_bas {α : Type*} (M : Matroid α) (x : Fin 9 → α) (i j k : Fin 9) :
    evalLit (matroidEnv M x) (-(basVar i j k : Int)) = true ↔ ¬IsBaseTriple M (x i) (x j) (x k) := by
  have hpos : ((basVar i j k : Nat) : Int) > 0 := by
    have := (basVar_bounds_and_decode i j k).1; omega
  have hn1 : ¬(-((basVar i j k : Nat) : Int) > 0) := by omega
  have hn2 : -((basVar i j k : Nat) : Int) < 0 := by omega
  unfold evalLit
  rw [(ite_eq_right_iff.mpr (fun h => (hn1 h).elim)), (ite_eq_left_iff.mpr (fun h => absurd hn2 h)),
      Int.natAbs_neg, Int.natAbs_natCast, Bool.not_eq_true', ← Bool.not_eq_true,
      matroidEnv_basVar M x i j k]

inductive AxSpec
  | parTrans (i j k : Fin 9)
  | parNotBas (x y z : Fin 9)
  | parSubst (x xp y z : Fin 9)
  | lineUniq (x y a w : Fin 9)
  | basLine (d0 d1 d2 x y : Fin 9)
  | dupNotBas (x y : Fin 9)

def AxSpec.toClause : AxSpec → List Int
  | .parTrans i j k => [-(parVar i j : Int), -(parVar j k : Int), (parVar i k : Int)]
  | .parNotBas x y z => [-(parVar x y : Int), -(basVar x y z : Int)]
  | .parSubst x xp y z => [-(parVar x xp : Int), -(basVar x y z : Int), (basVar xp y z : Int)]
  | .lineUniq x y a w =>
    [(parVar x y : Int), (basVar x y a : Int), (parVar x a : Int),
     -(basVar x y w : Int), (basVar x a w : Int)]
  | .basLine d0 d1 d2 x y =>
    [-(basVar d0 d1 d2 : Int), (parVar x y : Int),
     (basVar d0 x y : Int), (basVar d1 x y : Int), (basVar d2 x y : Int)]
  | .dupNotBas x y => [-(basVar x x y : Int)]

def fin9OfNat (n : Nat) : Fin 9 :=
  ⟨n % 9, Nat.mod_lt _ (by decide)⟩

def decodeAxCode (code : Nat) : AxSpec :=
  let tag := code % 8
  let r := code / 8
  let a0 := fin9OfNat r
  let a1 := fin9OfNat (r / 9)
  let a2 := fin9OfNat (r / 81)
  let a3 := fin9OfNat (r / 729)
  let a4 := fin9OfNat (r / 6561)
  if tag == 0 then .parTrans a0 a1 a2
  else if tag == 1 then .parNotBas a0 a1 a2
  else if tag == 2 then .parSubst a0 a1 a2 a3
  else if tag == 3 then .lineUniq a0 a1 a2 a3
  else if tag == 4 then .basLine a0 a1 a2 a3 a4
  else .dupNotBas a0 a1

def decodeAxClause (code : Nat) : List Int :=
  (decodeAxCode code).toClause

lemma AxSpec.sound {α : Type*} {M : Matroid α} {a0 b0 c0 : α}
    (h0 : IsBaseTriple M a0 b0 c0) {x : Fin 9 → α}
    (hInd : ∀ i : Fin 9, M.Indep ({x i} : Set α)) (spec : AxSpec) :
    evalClause (matroidEnv M x) spec.toClause = true := by
  classical
  cases spec with
  | parTrans i j k =>
    simp only [AxSpec.toClause, evalClause, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, evalLit_neg_par, evalLit_pos_par]
    by_cases h1 : Par M (x i) (x j)
    · by_cases h2 : Par M (x j) (x k)
      · exact Or.inr (Or.inr (par_trans h0 h1 h2))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  | parNotBas a b c =>
    simp only [AxSpec.toClause, evalClause, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, evalLit_neg_par, evalLit_neg_bas]
    by_cases h1 : Par M (x a) (x b)
    · exact Or.inr (par_not_isBaseTriple h1)
    · exact Or.inl h1
  | parSubst a ap b c =>
    simp only [AxSpec.toClause, evalClause, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, evalLit_neg_par, evalLit_neg_bas, evalLit_pos_bas]
    by_cases h1 : Par M (x a) (x ap)
    · by_cases h2 : IsBaseTriple M (x a) (x b) (x c)
      · exact Or.inr (Or.inr (isBaseTriple_congr_par h2 h1))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  | lineUniq a b c w =>
    simp only [AxSpec.toClause, evalClause, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, evalLit_pos_par, evalLit_pos_bas, evalLit_neg_bas]
    by_cases hxy : Par M (x a) (x b)
    · exact Or.inl hxy
    · by_cases hxya : IsBaseTriple M (x a) (x b) (x c)
      · exact Or.inr (Or.inl hxya)
      · by_cases hxa : Par M (x a) (x c)
        · exact Or.inr (Or.inr (Or.inl hxa))
        · by_cases hxyw : IsBaseTriple M (x a) (x b) (x w)
          · have hnp_xy : NonPar M (x a) (x b) := by
              by_contra hnp
              exact hxy ⟨hInd a, hInd b, hnp⟩
            have hnp_xa : NonPar M (x a) (x c) := by
              by_contra hnp
              exact hxa ⟨hInd a, hInd c, hnp⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr (isBaseTriple_line_uniq h0 hnp_xy hxya hnp_xa hxyw))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hxyw)))
  | basLine d0 d1 d2 a b =>
    simp only [AxSpec.toClause, evalClause, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, evalLit_neg_bas, evalLit_pos_par, evalLit_pos_bas]
    by_cases hd : IsBaseTriple M (x d0) (x d1) (x d2)
    · by_cases hp : Par M (x a) (x b)
      · exact Or.inr (Or.inl hp)
      · have hnp : NonPar M (x a) (x b) := by
          by_contra h
          exact hp ⟨hInd a, hInd b, h⟩
        rcases exists_isBaseTriple_of_nonPar hd hnp with h1 | h2 | h3
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
    · exact Or.inl hd
  | dupNotBas a b =>
    simp only [AxSpec.toClause, evalClause, List.any_cons, List.any_nil, Bool.or_false,
      evalLit_neg_bas]
    intro hB
    exact hB.1 rfl

lemma decodeAxClause_sound {α : Type*} {M : Matroid α} {a0 b0 c0 : α}
    (h0 : IsBaseTriple M a0 b0 c0) {x : Fin 9 → α}
    (hInd : ∀ i : Fin 9, M.Indep ({x i} : Set α))
    {codes : List Nat} {cl : List Int} (hcl : cl ∈ codes.map decodeAxClause) :
    evalClause (matroidEnv M x) cl = true := by
  rw [List.mem_map] at hcl
  rcases hcl with ⟨code, _, rfl⟩
  exact AxSpec.sound h0 hInd (decodeAxCode code)

end Bridge9

/-! ## Section 4: Pure-Kernel Refutation Certificates for Brualdi, Chan, and Two-by-Two Splice -/

def permsFin3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

def permOfTriple : (Fin 3 × Fin 3 × Fin 3) → Equiv.Perm (Fin 3)
  | (0, 1, 2) => Equiv.refl (Fin 3)
  | (0, 2, 1) => Equiv.swap 1 2
  | (1, 0, 2) => Equiv.swap 0 1
  | (1, 2, 0) => (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  | (2, 0, 1) => (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | (2, 1, 0) => Equiv.swap 0 2
  | _ => Equiv.refl (Fin 3)

private lemma permOfTriple_apply :
    ∀ t ∈ permsFin3,
      permOfTriple t 0 = t.1 ∧ permOfTriple t 1 = t.2.1 ∧ permOfTriple t 2 = t.2.2 := by
  decide

private def brualdiAxHead : List Nat := [1369, 793, 3457, 153, 3545, 2969, 3553, 2977, 2337, 12530, 12602, 12674, 30754, 29394, 31778, 31922, 31138, 31251, 31971, 31395, 14267, 7795, 8443, 9091, 30043, 18451, 30115]
private def brualdiAxTail : List Nat := [14931, 29475, 7811, 13643, 9107, 14939, 29411, 23587, 211324, 113628, 114348, 114364, 293, 157]

private def brualdiSteps : List (List Int × List (Nat × Int)) :=
[
  ([87, 91], [(1, 94), (12, -19), (39, 16), (0, 51), (11, -14), (19, -7), (33, 72), (4, -85), (16, 0)]),
  ([91, 13, -93], [(46, 87), (3, -70), (0, 51), (8, -5), (31, 85), (1, 94), (19, -7), (15, -11), (23, 72), (4, 0)]),
  ([-93, 85], [(0, 51), (9, -13), (47, 91), (2, -60), (14, -7), (8, -5), (31, 70), (3, -87), (1, 94), (12, -19), (6, -4), (10, -18), (28, 84), (22, 59), (18, -9), (29, -89), (32, 0)]),
  ([-70, 85], [(0, 51), (1, 94), (12, -19), (3, -87), (16, -16), (39, 91), (2, -60), (14, -7), (6, -4), (48, -93), (20, -9), (26, 59), (8, -5), (29, -89), (32, 0)]),
  ([85], [(0, 51), (49, -70), (15, -11), (44, -66), (1, 94), (8, -5), (43, 60), (2, -91), (13, -20), (45, -52), (42, -92), (36, -67), (48, -93), (37, -69), (40, 0)]),
  ([70, 93], [(0, 51), (15, -11), (50, 85), (4, -72), (1, 94), (11, -14), (5, -2), (17, -12), (25, 67), (34, 73), (8, -5), (45, -52), (41, 60), (38, 91), (2, 0)]),
  ([87], [(1, 94), (21, -11), (50, 85), (4, -72), (0, 51), (46, 91), (2, -60), (14, -7), (24, 0)]),
  ([], [(0, 51), (52, 87), (3, -70), (15, -11), (50, 85), (4, -72), (1, 94), (11, -14), (6, -4), (51, 93), (9, -13), (27, 69), (8, -5), (7, -7), (23, 91), (2, -60), (30, -74), (35, 0)])
]

private def brualdiInit : List (List Int) :=
  [[(basVar 0 1 2 : Int)], [(basVar 3 4 5 : Int)],
   [-(basVar 3 1 2 : Int), -(basVar 0 4 5 : Int)],
   [-(basVar 4 1 2 : Int), -(basVar 0 3 5 : Int)],
   [-(basVar 5 1 2 : Int), -(basVar 0 3 4 : Int)]]

private def brualdiDB : ClauseDB :=
  [brualdiInit ++ brualdiAxHead.map decodeAxClause, brualdiAxTail.map decodeAxClause]

private lemma brualdi_rup_valid : verifyRUPProof brualdiDB brualdiSteps = true := by
  decide

/-- **Rank-3 Symmetric Basis Exchange (Brualdi's Exchange Property at Rank 3)**:
Given two `3`-element bases `(a₀, a₁, a₂)` and `(b₀, b₁, b₂)` of `M`, `a₀` can be symmetrically
exchanged with one of `b₀, b₁, b₂` so that both resulting triples are bases of `M`. -/
theorem rank3_symmetric_exchange {α : Type*} {M : Matroid α}
    {a0 a1 a2 b0 b1 b2 : α}
    (ha : IsBaseTriple M a0 a1 a2) (hb : IsBaseTriple M b0 b1 b2) :
    (IsBaseTriple M b0 a1 a2 ∧ IsBaseTriple M a0 b1 b2) ∨
    (IsBaseTriple M b1 a1 a2 ∧ IsBaseTriple M a0 b0 b2) ∨
    (IsBaseTriple M b2 a1 a2 ∧ IsBaseTriple M a0 b0 b1) := by
  classical
  by_contra hnot
  let x : Fin 9 → α := ![a0, a1, a2, b0, b1, b2, a0, a1, a2]
  have hIa := indep_singleton_of_isBaseTriple ha
  have hIb := indep_singleton_of_isBaseTriple hb
  have hInd : ∀ i : Fin 9, M.Indep ({x i} : Set α) := by
    intro i; fin_cases i
    · exact hIa.1
    · exact hIa.2.1
    · exact hIa.2.2
    · exact hIb.1
    · exact hIb.2.1
    · exact hIb.2.2
    · exact hIa.1
    · exact hIa.2.1
    · exact hIa.2.2
  apply verifyRUPProof_sound (env := matroidEnv M x) brualdiSteps brualdiDB _ brualdi_rup_valid
  intro blk hblk cl hcl
  simp only [brualdiDB, List.mem_cons, List.not_mem_nil, or_false] at hblk
  rcases hblk with rfl | rfl
  · rw [List.mem_append] at hcl
    rcases hcl with hinit | hax
    · simp only [brualdiInit, List.mem_cons, List.not_mem_nil, or_false] at hinit
      rcases hinit with rfl | rfl | rfl | rfl | rfl
      · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact ha
      · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hb
      · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, evalLit_neg_bas]
        by_cases h1 : IsBaseTriple M (x 3) (x 1) (x 2)
        · exact Or.inr (fun h2 => hnot (Or.inl ⟨h1, h2⟩))
        · exact Or.inl h1
      · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, evalLit_neg_bas]
        by_cases h1 : IsBaseTriple M (x 4) (x 1) (x 2)
        · exact Or.inr (fun h2 => hnot (Or.inr (Or.inl ⟨h1, h2⟩)))
        · exact Or.inl h1
      · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, evalLit_neg_bas]
        by_cases h1 : IsBaseTriple M (x 5) (x 1) (x 2)
        · exact Or.inr (fun h2 => hnot (Or.inr (Or.inr ⟨h1, h2⟩)))
        · exact Or.inl h1
    · exact decodeAxClause_sound ha hInd hax
  · exact decodeAxClause_sound ha hInd hcl

private def add3 (t : Fin 3) : Fin 9 := ⟨3 + t.1, by omega⟩
private def add6 (t : Fin 3) : Fin 9 := ⟨6 + t.1, by omega⟩

private def chanPairs : List ((Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3)) :=
  permsFin3.flatMap (fun pB => permsFin3.map (fun pC => (pB, pC)))

private def chanNegClauses : List (List Int) :=
  chanPairs.map (fun (pB, pC) =>
    [-(basVar 0 (add3 pB.1) (add6 pC.1) : Int),
     -(basVar 1 (add3 pB.2.1) (add6 pC.2.1) : Int),
     -(basVar 2 (add3 pB.2.2) (add6 pC.2.2) : Int)])

private def chanSub1AxHead : List Nat := [936, 1584, 5472, 1008, 5544, 1152, 1872, 1592, 4832, 5480, 1664, 4904, 5552, 1808, 3752, 1880, 3824, 4840, 4264, 5560, 3112, 3832, 2688, 3336]

private def chanSub1AxBlocks : List (List Nat) :=
[
  [
    3984, 4632, 5280, 2760, 3408, 5352, 3120, 3768,
    3192, 3840, 3344, 3992, 5288, 4064, 4712, 3776,
    3848, 4000, 4648, 5296, 5368, 5304, 4872, 5312,
    5384, 5528, 1369, 793, 4105, 937, 1585, 3529
  ],
  [
    4825, 5473, 1009, 1657, 2305, 4897, 2377, 1153,
    5689, 2521, 3817, 153, 1521, 2817, 3465, 4113,
    4761, 3537, 4833, 5481, 369, 1665, 2313, 2961,
    4257, 4905, 5553, 2385, 5625, 513, 1809, 2457
  ],
  [
    3105, 3753, 5697, 1881, 2529, 3177, 3825, 4473,
    5121, 881, 4121, 5417, 305, 953, 2249, 4841,
    5489, 377, 4265, 4913, 5561, 2393, 3041, 4985,
    5633, 521, 1169, 2465, 3113, 3761, 5705, 593
  ],
  [
    1241, 3185, 3833, 4481, 5129, 3553, 2977, 457,
    529, 4417, 5713, 601, 4489, 5137, 2337, 2409,
    3705, 1185, 1833, 2481, 3777, 4425, 5721, 1257,
    1905, 2553, 3849, 5145, 473, 2417, 5009, 5657
  ],
  [
    545, 1193, 1841, 2489, 3137, 4433, 5729, 617,
    1265, 1913, 2561, 3209, 4505, 5153, 5737, 5161,
    4521, 12674, 41834, 30314, 30962, 12890, 31034, 37514,
    36514, 35290, 41122, 42418, 48250, 44362, 12034, 35362
  ],
  [
    41194, 36658, 42490, 48322, 49618, 51562, 23770, 29602,
    19234, 12178, 18010, 29674, 19306, 25138, 30970, 49762,
    50410, 18082, 23914, 29746, 19378, 25210, 38818, 44650,
    6138, 35298, 41778, 47610, 44370, 50202, 51498, 6210
  ],
  [
    35370, 47034, 36018, 41850, 47682, 43794, 49626, 50922,
    51570, 6354, 18018, 23850, 29682, 18666, 24498, 30330,
    47826, 50418, 18090, 23922, 29754, 24570, 44658, 42218,
    48050, 31850, 37682, 49346, 44162, 49994, 40994, 31922
  ],
  [
    43586, 49418, 12842, 24506, 32282, 32354, 29842, 44098,
    49930, 31210, 42874, 38338, 44170, 51298, 17674, 47482,
    37114, 42946, 38410, 44242, 50074, 50722, 18034, 12850,
    18682, 30346, 47842, 30994, 31642, 50434, 18106, 12922
  ],
  [
    30418, 19402, 31714, 47994, 42810, 49290, 48066, 25386,
    37050, 42882, 43530, 49362, 50658, 24162, 47490, 25458,
    42954, 48786, 37770, 43602, 49434, 50730, 51378, 12210,
    18042, 12858, 18690, 24522, 19338, 25170, 48498, 25818
  ],
  [
    18114, 12930, 24594, 25242, 42738, 25890, 42890, 31874,
    43538, 49370, 44186, 50018, 51314, 43610, 49442, 44258,
    50090, 51386, 51530, 49658, 51602, 49954, 24754, 30586,
    37714, 38362, 50026, 17698, 30010, 47506, 31954, 37786
  ],
  [
    49450, 38434, 50098, 50746, 29434, 50818, 35338, 47002,
    12658, 30154, 47650, 30802, 48298, 37282, 48946, 50242,
    50890, 35410, 36058, 47722, 25042, 36706, 48370, 49666,
    50962, 44130, 31890, 43554, 38370, 44202, 44850, 41682
  ],
  [
    42978, 31962, 43626, 38442, 44274, 41178, 30810, 42474,
    38586, 44418, 45066, 12738, 24402, 36066, 41898, 25050,
    36714, 42546, 37362, 43194, 38010, 43842, 45138, 25347,
    37659, 33771, 51267, 22755, 25419, 31251, 20883, 38379
  ],
  [
    44211, 33195, 22827, 30027, 35859, 47523, 30675, 36507,
    37803, 43635, 38451, 10587, 33915, 17067, 28731, 48891,
    33339, 43131, 49755, 13619, 36947, 48611, 14267, 37595,
    49259, 14915, 44075, 15563, 21395, 27227, 16211, 16859
  ],
  [
    25427, 37091, 48755, 31907, 37739, 43571, 49403, 38387,
    44219, 50051, 27371, 33203, 22187, 28019, 33851, 51347,
    22835, 28667, 34499, 46163, 23555, 24851, 30683, 27443,
    16427, 33923, 17075, 28739, 29459, 19091, 30755, 36587
  ],
  [
    48251, 50195, 22331, 33995, 51491, 46307, 41195, 47027,
    36659, 42491, 48323, 37955, 43787, 49619, 16571, 51563,
    28883, 48395, 43859, 49691, 48467, 3107, 49763, 36875,
    3179, 36955, 8443, 9091, 9739, 21403, 22051, 11035
  ],
  [
    28531, 37027, 48691, 20179, 37675, 43507, 49339, 26659,
    38323, 44155, 49987, 21475, 22123, 27955, 33787, 22771,
    28603, 34435, 46099, 47539, 26803, 34579, 41779, 47611,
    9379, 38539, 44371, 22339, 34003, 34651, 47035, 24355
  ],
  [
    36019, 41851, 47683, 37963, 43795, 49627, 28243, 51571,
    23059, 49051, 43867, 49699, 27019, 50347, 47827, 49771,
    44011, 35667, 36315, 14283, 37611, 38259, 44091, 16227,
    27891, 11043, 34371, 46755, 36387, 44163, 15651, 16299
  ],
  [
    16947, 35811, 28683, 29475, 46971, 30123, 35955, 34011,
    5499, 47691, 10107, 47187, 14939, 21419, 10403, 16235,
    11051, 16883, 34379, 2051, 15011, 50003, 3995, 16307,
    22139, 33803, 51299, 5291, 16955, 29339, 35819, 41651
  ],
  [
    47483, 9251, 44243, 50075, 4067, 33227, 33875, 51371,
    5363, 11195, 34523, 46187, 30059, 35891, 30707, 42371,
    10619, 33947, 34595, 35387, 36035, 41867, 47699, 7523,
    36683, 42515, 48347, 4931, 10763, 16595, 39923, 51587
  ],
  [
    11411, 17243, 46403, 48419, 44531, 50363, 47843, 48491,
    50435, 15515, 9763, 15595, 10411, 16243, 16891, 24739,
    48067, 48715, 14371, 37699, 43531, 15667, 21499, 27331,
    4651, 16315, 27979, 39643, 51307, 5299, 16963, 22795
  ],
  [
    28627, 46123, 24163, 35827, 41659, 47491, 49435, 27403,
    4723, 10555, 28051, 11203, 28699, 46195, 24235, 41731,
    24883, 48211, 10627, 16459, 28123, 11275, 17107, 28771,
    35971, 41803, 47635, 36619, 42451, 48283, 4867, 10699
  ],
  [
    39859, 17179, 40507, 46339, 41947, 47779, 42595, 48427,
    8899, 51667, 12859, 47851, 36835, 11563, 10987, 16819,
    18195, 18843, 14307, 14955, 20787, 22083, 22731, 18915,
    13731, 23523, 29355, 46851, 3435, 34539, 24243, 30075
  ],
  [
    1563, 34611, 29499, 48291, 15243, 23739, 24387, 41883,
    49155, 50451, 3867, 7835, 14315, 16907, 13739, 14387,
    31883, 37715, 49379, 16979, 22811, 34475, 24179, 31955,
    49451, 22883, 34547, 24251, 30083, 47579, 24899, 30731
  ],
  [
    32027, 28787, 34619, 18491, 30155, 30803, 36635, 23027,
    34691, 36059, 47723, 25043, 48371, 38003, 49667, 17267,
    28931, 47795, 48443, 49739, 50387, 31091, 9059, 20723,
    9707, 15539, 29875, 8491, 14323, 31819, 10435, 29299
  ],
  [
    24763, 42259, 2083, 14395, 31891, 43555, 44203, 33187,
    16339, 22171, 28003, 33835, 24187, 30019, 41683, 37147,
    2803, 31963, 43627, 9283, 26779, 44275, 33907, 23611,
    24259, 41755, 24907, 42403, 33979, 30163, 35995, 41827
  ],
  [
    7483, 30811, 36643, 42475, 9427, 44419, 34051, 12739,
    18571, 24403, 36067, 41899, 25051, 36715, 38011, 10795,
    28291, 41971, 42619, 44563, 12883, 9643, 15475, 217156,
    374620, 222988, 392116, 444604, 345460, 397948, 450436, 462100
  ],
  [
    317596, 463396, 266404, 447844, 219172, 452452, 405796, 395428,
    348772, 454396, 109084, 390316, 108508, 58036, 163012, 291316,
    110596, 163156, 334524, 445332, 271020, 323508, 335172, 288516,
    445980, 399324, 451812, 324156, 335820, 452460, 219828, 336468
  ],
  [
    289812, 447276, 220476, 272964, 337116, 401268, 453756, 273612,
    378588, 337764, 396084, 401916, 454404, 381900, 114276, 324228,
    115572, 232212, 56028, 324300, 376788, 382620, 394284, 464268,
    114996, 115644, 383916, 465564, 116292, 378732, 115068, 57396
  ],
  [
    116364, 279084, 290748, 116508, 227316, 329420, 330068, 115580,
    116228, 382628, 435116, 464276, 115004, 430580, 290612, 116300,
    378740, 384572, 402068, 453980, 174116, 116444, 227252, 291404,
    291476, 114364, 271828, 376804, 382636, 435124, 458452, 464284
  ],
  [
    384580, 109252, 174700, 168292, 163180, 115092, 115740, 58068,
    110556, 116388, 279684, 384660, 115812, 291420, 116532, 227340,
    291492, 115820, 116468, 273932, 279764, 291428, 110708, 116540,
    448964, 221524, 227356, 291508, 77, 149, 221, 365
  ],
  [
    437, 13, 157, 301, 373, 445, 517, 93,
    237, 309, 453, 525, 597, 29, 101, 173,
    317, 461, 533, 181, 397, 541, 613, 117,
    189, 333, 621, 269, 205, 349, 421, 637
  ],
  [
    357, 429
  ]
]

private def chanSub1Init : List (List Int) :=
  [[(basVar 0 1 2 : Int)], [(basVar 3 4 5 : Int)], [(basVar 6 7 8 : Int)], [(basVar 0 3 6 : Int)]]

private def chanSub1DB : ClauseDB :=
  let pre := chanSub1Init ++ chanNegClauses
  [pre.take 32, pre.drop 32 ++ chanSub1AxHead.map decodeAxClause] ++
    chanSub1AxBlocks.map (List.map decodeAxClause)

private def chanSub1Batch1 : List (List Int × List (Nat × Int)) :=
[
  ([189, 147, 41, -117, 32, 182, -148, 26, -191, 192, 196], [(309, -13), (2, 200), (207, -43), (882, 39), (161, -178), (0, 51), (91, -4), (387, -31), (799, 138), (35, -177), (277, -70), (538, 69), (648, 176), (1, 94), (174, -20), (195, -34), (812, -199), (883, 42), (61, 18), (333, -92), (145, -84), (222, -17), (188, -27), (369, -24), (771, 114), (765, -119), (772, 121), (728, 118), (26, 0)]),
  ([170, -118, -119, 32, 41, 178, 39, -174], [(280, -8), (0, 51), (213, -37), (91, -4), (543, 169), (828, 176), (21, -137), (139, -9), (107, -5), (563, 60), (26, -138), (607, 0)]),
  ([-170, -174, 32, 26, -172, -117, -119, 34, 147, 199, 41, 178], [(3, 108), (0, 51), (91, -4), (1021, -50), (92, -7), (131, -38), (835, 177), (7, -136), (35, -138), (599, -59), (102, -22), (939, 146), (22, -112), (15, -114), (754, -105), (906, 0)]),
  ([196, 190, 199, 192, 198], [(0, 51), (107, -5), (2, 200), (207, -43), (883, 42), (408, -34), (208, -44), (815, -147), (1, 94), (174, -20), (80, -41), (372, -27), (3, 108), (102, -22), (758, 187), (778, 117), (389, -32), (200, -182), (991, 197), (435, 148), (370, -26), (990, 191), (1058, 189), (163, -39), (166, -19), (73, -40), (847, 174), (92, -7), (167, -25), (769, -120), (597, 87), (202, -184), (602, 172), (432, 119), (816, -149), (978, -178), (1060, -170), (353, -85), (263, -18), (971, -93), (551, -70), (436, 121), (1059, -118), (299, -12), (576, 106), (215, -37), (44, -16), (91, -4), (539, 84), (685, 145), (36, -113), (484, 0)]),
  ([190, 143, 141, 198, 199, 192], [(3, 108), (92, -7), (2, 200), (389, -32), (207, -43), (372, -27), (102, -22), (758, 187), (778, 117), (208, -44), (1, 94), (165, -14), (615, 148), (802, 197), (823, 33), (1061, 196), (396, 178), (28, -137), (10, -146), (796, 30), (312, -73), (327, -17), (206, -35), (167, -25), (776, 154), (397, 115), (883, 42), (166, -19), (73, -40), (769, -120), (597, 87), (202, -184), (602, 172), (433, 147), (8, -113), (282, -8), (613, 88), (694, 118), (12, -136), (234, -57), (0, 51), (90, -2), (614, 109), (30, -145), (235, -82), (451, 0)]),
  ([-178, 38, 141, -197, 32, 143, 34, 149, 199, -42, -118], [(3, 108), (92, -7), (12, -136), (600, -72), (173, -40), (1, 94), (357, 179), (10, -146), (430, -195), (2, 200), (208, -44), (437, -198), (842, -177), (856, 173), (203, -185), (262, -18), (52, -17), (431, 93), (698, -92), (706, 85), (713, 147), (17, -112), (456, 11), (165, -14), (612, 172), (8, -113), (523, 12), (0, 51), (90, -2), (40, 0)]),
  ([177, -118, 41, 178, -197, 34, 40, 38, -179, 185, 198], [(835, -170), (0, 51), (107, -5), (120, -17), (1, 94), (174, -20), (672, -92), (673, -93), (690, -85), (166, -19), (718, 88), (674, -149), (692, -146), (722, 148), (891, 176), (26, -138), (336, -18), (691, 121), (746, -147), (921, -70), (997, 106), (552, 119), (170, -32), (416, -39), (985, 60), (559, 174), (1059, 0)]),
  ([170, -177, 147, 32, -148, 26, -191, 192, 196, -190, -42, -195], [(3, 108), (92, -7), (0, 51), (213, -37), (91, -4), (107, -5), (353, -85), (203, -185), (228, -17), (430, 146), (521, 134), (553, 18), (381, -31), (799, 138), (35, -117), (256, -105), (455, 59), (562, 39), (159, -169), (461, 172), (436, 121), (338, 114), (15, 0)]),
  ([-118, -33, 192, 199, 198], [(2, 200), (181, -155), (426, -41), (246, -38), (177, -141), (1, 94), (180, -149), (292, -32), (208, -44), (316, 148), (802, 197), (179, -143), (351, -34), (174, -20), (317, -185), (370, -26), (400, 191), (677, 121), (738, 42), (1063, -178), (166, -19), (73, -40), (165, -14), (658, 179), (1064, 177), (355, -93), (395, -147), (396, -196), (1062, 190), (314, 195), (1065, 170), (160, -39), (858, 174), (200, -182), (260, -18), (731, 119), (7, -136), (310, -72), (3, 108), (92, -7), (612, 172), (430, 146), (22, -112), (102, -22), (770, 117), (1060, 0)]),
  ([-177, 118, 26, 199, -197, 32, 192, -191, -190, 149, -33], [(3, 108), (5, -147), (1, 94), (316, 148), (2, 200), (208, -44), (179, -143), (351, -34), (825, -196), (174, -20), (317, -185), (677, 121), (738, 42), (314, 195), (1065, 170), (172, -40), (160, -39), (398, 179), (183, -41), (315, -93), (681, -178), (858, 174), (165, -14), (133, -38), (52, -17), (371, -27), (427, 85), (693, 119), (7, -136), (310, -72), (92, -7), (612, 172), (115, -12), (629, 92), (735, 146), (22, -112), (102, -22), (770, 117), (1060, 0)]),
  ([147, -113, 39, 170, -137, 34, 146, -42], [(59, -18), (0, 51), (91, -4), (353, -85), (539, 84), (712, 145), (1, 94), (203, -185), (293, -40), (127, -30), (430, -195), (2, 200), (208, -44), (788, 197), (433, -196), (859, 174), (36, 0)]),
  ([-33, 192, 199], [(1, 94), (165, -14), (2, 200), (181, -155), (426, -41), (317, -185), (658, 179), (182, -198), (1066, -118), (370, -26), (180, -149), (292, -32), (208, -44), (316, 148), (802, 197), (400, 191), (179, -143), (177, -141), (1062, 190), (1067, -177), (283, -8), (174, -20), (677, 121), (738, 42), (429, -188), (862, 38), (354, -92), (299, -12), (660, 113), (0, 51), (107, -5), (55, -39), (131, -170), (351, -34), (736, 156), (377, -30), (393, -146), (796, 137), (1068, 147), (8, -172), (241, -57), (90, -2), (652, 73), (3, 108), (167, -25), (359, -23), (434, 120), (767, 109), (20, -176), (242, -67), (500, 0)]),
  ([172, -38, -147, 37, 181, 40], [(1, 94), (165, -14), (3, 108), (92, -7), (241, -57), (0, 51), (90, -2), (243, -82), (451, -87), (611, 72), (616, 179), (855, 176), (66, -8), (452, 103), (468, 109), (20, 0)]),
  ([146, 170, 192, -147, 27, -42], [(0, 51), (90, -2), (205, -199), (278, -39), (356, 196), (430, -195), (846, 38), (147, -18), (353, -85), (708, 17), (1, 94), (166, -19), (63, -8), (81, -23), (327, 73), (213, -37), (199, -181), (203, -185), (293, -40), (1070, 172), (8, -113), (503, 109), (20, -176), (242, -67), (174, -20), (74, -12), (471, -103), (194, -34), (375, -30), (2, 200), (438, 156), (809, 152), (530, 141), (9, -119), (225, -106), (475, 0)]),
  ([170, -147, 192, 27, -42], [(1, 94), (3, 108), (5, -177), (354, -92), (281, -8), (0, 51), (213, -37), (202, -184), (322, -41), (90, -2), (1071, 146), (205, -199), (247, -38), (479, 167), (827, 176), (20, -109), (167, -25), (166, -19), (121, -17), (718, 88), (107, -5), (1026, -52), (353, -85), (942, 60), (27, -110), (606, 0)]),
  ([-147, 33, -42, 192, 27], [(3, 108), (102, -22), (1, 94), (174, -20), (1072, 170), (201, -183), (227, -17), (2, 200), (438, 156), (131, -38), (5, -177), (202, -184), (322, -41), (835, 178), (10, -146), (740, 118), (354, -92), (744, 121), (203, -185), (293, -40), (357, 179), (856, 173), (17, -112), (773, 117), (157, -31), (729, -149), (791, 142), (29, 0)]),
  ([-170, 192, 199], [(3, 108), (92, -7), (2, 200), (207, -43), (883, 42), (131, -38), (52, -17), (408, -34), (427, 85), (1069, -33), (372, -27), (1073, -147), (697, 146), (129, -30), (1, 94), (174, -20), (10, -178), (355, -93), (160, -39), (59, -18), (732, -149), (784, 141), (206, -35), (777, 156), (742, 119), (9, -172), (352, -87), (166, -19), (720, 89), (723, 148), (80, -41), (835, 177), (7, -136), (324, -16), (73, -40), (357, 179), (858, 174), (34, -117), (458, 0)]),
  ([172, -146, -39, 37, 181, 40], [(1, 94), (165, -14), (3, 108), (92, -7), (274, -59), (0, 51), (91, -4), (276, -84), (454, -87), (611, 72), (616, 179), (855, 176), (69, -9), (455, 105), (537, 110), (27, 0)]),
  ([-146, -92, 27, 13, 181, 40, 147, 85, 196, 183, 170], [(0, 51), (107, -5), (113, -12), (510, 70), (3, 108), (10, -178), (560, 39), (213, -37), (1075, 172), (119, -17), (521, 134), (553, 18), (15, -114), (338, -121), (695, 118), (2, 200), (369, -24), (206, -35), (380, -31), (818, 153), (586, 142), (14, 0)]),
  ([-177, 170, 199, 34, -42, -156], [(0, 51), (213, -37), (44, -16), (90, -2), (203, -185), (228, -17), (353, -85), (473, 82), (428, 92), (190, -27), (303, -13), (199, -181), (1, 94), (293, -40), (3, 108), (5, -147), (433, -196), (201, -183), (1076, -146), (684, 145), (133, -38), (698, 149), (362, -23), (167, -25), (740, 118), (107, -5), (1026, -52), (958, 106), (37, -110), (760, 109), (30, -178), (355, -93), (382, -31), (2, 200), (208, -44), (488, -134), (357, 179), (289, -9), (545, 60), (556, 138), (793, 197), (430, -195), (857, 173), (165, -14), (654, 74), (367, -24), (1034, -107), (965, 114), (31, 0)]),
  ([178, 32, -145, 170, 23, 27, 192, 147, -148, -117, -106, 177, -42], [(0, 51), (107, -5), (1, 94), (174, -20), (354, -92), (355, -93), (1044, -95), (919, -70), (205, -199), (1069, -33), (202, -184), (322, -41), (200, -182), (928, 121), (176, -26), (929, 191), (433, -196), (1058, 189), (263, -18), (732, -149), (800, 143), (891, 176), (432, 119), (21, -137), (298, -12), (163, -39), (353, -85), (985, 60), (559, 174), (36, -113), (484, 0)]),
  ([172, -145, 170, 23, 27, 192, 147, -106, 177, -42, -194], [(0, 51), (107, -5), (353, -85), (3, 108), (92, -7), (352, -87), (1, 94), (166, -19), (597, 120), (388, -32), (101, -16), (465, 136), (598, 148), (458, 117), (1078, 178), (30, -109), (328, -17), (12, -118), (487, 0)]),
  ([-178, -172, 147, -156, 85, 182, 92, 34, 199, 185], [(262, -18), (144, -13), (1, 94), (174, -20), (643, 93), (706, 17), (714, 149), (190, -27), (742, 119), (9, -141), (330, 0)]),
  ([-17, -176, -148, -106], [(329, 137), (225, 119), (21, 0)]),
  ([146, 192, 199], [(1074, -170), (2, 200), (408, -34), (207, -43), (883, 42), (206, -35), (372, -27), (777, 156), (1077, -177), (0, 51), (107, -5), (353, -85), (1, 94), (174, -20), (80, -41), (1069, -33), (1073, -147), (893, 145), (362, -23), (1054, -163), (933, -134), (1009, 106), (208, -44), (824, -195), (433, -196), (895, 194), (1079, 172), (200, -182), (354, -92), (203, -185), (1080, -178), (891, 176), (166, -19), (355, -93), (1044, -95), (919, -70), (998, -149), (724, 148), (1081, -17), (487, 118), (985, 60), (290, -32), (165, -14), (657, 143), (1006, -198), (801, 197), (73, -40), (56, -38), (357, 179), (1064, 0)]),
  ([192, 199], [(0, 51), (91, -4), (107, -5), (2, 200), (207, -43), (883, 42), (1074, -170), (353, -85), (1082, 146), (121, -17), (521, 134), (1069, -33), (372, -27), (1073, -147), (553, 18), (1, 94), (166, -19), (73, -40), (247, -38), (357, 179), (408, -34), (206, -35), (777, 156), (1077, -177), (856, 173), (380, -31), (354, -92), (174, -20), (692, 149), (805, 142), (29, -117), (256, -105), (367, -24), (433, -196), (562, 39), (213, -37), (199, -181), (1075, 172), (14, -118), (258, -106), (540, 0)]),
  ([-146, 177, 170, -172, 147, 199], [(0, 51), (107, -5), (247, -38), (497, -70), (129, -30), (2, 200), (208, -44), (789, 195), (193, -34), (825, -196), (833, 39), (415, 134), (3, 108), (121, -17), (1083, 192), (204, -42), (163, -189), (341, -18), (553, 85), (162, -183), (702, 182), (11, -142), (219, -12), (419, 119), (9, -141), (485, 0)]),
  ([-41, 196, 40, -118, 170, 85, 182, 199, -194], [(421, 140), (0, 51), (107, -5), (1, 94), (319, -70), (985, 60), (24, -174), (244, -38), (496, 173), (321, -74), (335, -18), (120, -17), (520, 106), (552, 119), (19, 0)]),
  ([34, 177, 178, 199, 147, 170, -172, 17], [(0, 51), (107, -5), (1028, -83), (1084, -146), (697, -85), (931, -134), (1, 94), (2, 200), (208, -44), (825, -196), (171, -40), (372, -27), (206, -35), (820, 156), (740, 118), (700, -182), (824, -195), (895, 194), (1085, -41), (1046, -180), (920, -70), (985, 60), (891, 176), (26, -138), (556, 31), (236, -30), (492, 137), (21, -119), (385, 0)]),
  ([182, 70, 199, 147, -176, -172, 146, 17, -34], [(97, -11), (1, 94), (195, -148), (316, -33), (0, 51), (91, -4), (351, 143), (2, 200), (372, -27), (408, 192), (741, 118), (26, -138), (305, -13), (538, 69), (14, -142), (623, 140), (166, -19), (197, -156), (438, -42), (174, -20), (349, -93), (663, -92), (718, 88), (725, 184), (288, -9), (1039, -64), (348, -89), (994, 174), (24, 0)]),
  ([41, 177, 170, 199, 147, -172, 17, 178], [(3, 108), (1086, 34), (54, -30), (1, 94), (174, -20), (79, -33), (1084, -146), (0, 51), (107, -5), (1046, -180), (920, -70), (891, 176), (1087, 182), (522, 85), (526, 134), (11, -142), (783, 141), (134, -38), (836, 185), (334, -18), (349, -93), (1048, -98), (1002, 183), (4, 0)]),
  ([-182, -121, -172, -34, 198, 170], [(198, -199), (240, -30), (1, 94), (195, -148), (316, -33), (122, -17), (193, -146), (0, 51), (107, -5), (522, 85), (526, 134), (3, 108), (11, -142), (783, 141), (174, -20), (349, -93), (334, -18), (731, 119), (9, 0)])
]

private lemma chanSub1_batch1_valid : verifyRUPBatch chanSub1DB chanSub1Batch1 = true := by
  decide

private def chanSub1DB1 : ClauseDB := pushBatch chanSub1DB chanSub1Batch1

private def chanSub1Batch2 : List (List Int × List (Nat × Int)) :=
[
  ([177, 170, 199, -172, 17, 147, 178], [(1088, 41), (1, 94), (174, -20), (1083, 192), (424, 121), (1086, 34), (187, -198), (1089, -182), (320, -92), (728, 118), (14, -142), (423, -196), (171, -40), (349, -93), (690, -85), (0, 51), (2, 200), (208, -44), (403, -195), (895, 194), (1085, 0)]),
  ([182, 196, 31, 147, -172, -177, -192, 17], [(191, -27), (741, 118), (115, -12), (513, 92), (204, -42), (133, -38), (2, 200), (208, -44), (821, -199), (838, -195), (840, -170), (871, -183), (934, -134), (949, 142), (14, 0)]),
  ([170, 17, -172, 147, 178, 199], [(1090, 177), (115, -12), (1, 94), (174, -20), (0, 51), (107, -5), (512, 70), (303, -13), (3, 108), (560, 39), (164, -196), (2, 200), (208, -44), (88, -31), (1083, 192), (1091, 182), (11, -142), (572, -93), (628, 92), (237, -30), (1030, -132), (419, 119), (9, -141), (948, 146), (204, -42), (84, -18), (579, 114), (15, 0)]),
  ([34, 41, -170, 147, 199, -172, 178, -182], [(1, 94), (160, -39), (200, -42), (751, -183), (989, 174), (2, 200), (208, -44), (825, -196), (867, -198), (991, 197), (170, -32), (207, -43), (882, 189), (174, -20), (971, -93), (865, -185), (983, 121), (176, -26), (152, -24), (3, 108), (102, -22), (122, -17), (700, 146), (22, -112), (15, -114), (754, -105), (338, -18), (589, 119), (762, 117), (1060, 0)]),
  ([196, -34, -182, -172, -177, 39, 178, 199], [(2, 200), (369, -24), (133, -38), (832, 170), (1, 94), (195, -148), (316, -33), (3, 108), (11, -142), (183, -41), (867, -198), (938, 141), (9, -119), (200, -42), (350, -183), (408, 192), (877, 189), (174, -20), (349, -93), (865, -185), (983, 121), (306, -13), (587, 114), (588, 18), (102, -22), (989, 174), (34, -117), (372, -27), (755, -105), (763, 187), (0, 51), (91, -4), (1021, -50), (912, 169), (167, -25), (768, 110), (39, -181), (257, 0)]),
  ([-177, -182, 147, 178, 199, -172, -170], [(0, 51), (91, -4), (183, -41), (1093, 34), (160, -39), (1094, 196), (264, -18), (3, 108), (11, -142), (349, -93), (406, 183), (581, 13), (1, 94), (166, -19), (71, -32), (158, -31), (351, 143), (798, 138), (23, -112), (249, -105), (102, -22), (35, -117), (449, -84), (4, -141), (250, -134), (345, -85), (539, 0)]),
  ([-182, -170, 147, 199, -172, 178], [(1095, -177), (251, -13), (160, -39), (1036, -171), (3, 108), (11, -142), (592, -196), (2, 200), (208, -44), (854, -183), (970, -93), (200, -42), (207, -43), (883, 192), (877, 189), (1033, -71), (982, 114), (240, -30), (220, -12), (131, -38), (843, 195), (534, 141), (9, -119), (569, 18), (150, -24), (102, -22), (1, 94), (989, 174), (34, -117), (372, -27), (755, -105), (763, 187), (0, 51), (91, -4), (1021, -50), (912, 169), (167, -25), (768, 110), (39, -181), (257, 0)]),
  ([17, 178, 147, -172, 199], [(1092, 170), (220, -12), (1096, -182), (260, -18), (0, 51), (107, -5), (489, 85), (1083, 192), (204, -42), (705, -146), (713, 34), (3, 108), (702, 183), (4, -141), (347, -92), (1, 94), (174, -20), (483, 70), (2, 200), (372, -27), (741, 118), (14, -142), (349, -93), (628, 0)]),
  ([-170, 142, -17, 147, 178, 199], [(3, 108), (92, -7), (0, 51), (107, -5), (226, -134), (229, -195), (495, 30), (90, -2), (45, -29), (117, -85), (427, -42), (122, -182), (131, -38), (116, -82), (255, -18), (272, -31), (557, -70), (575, -93), (1, 94), (174, -20), (227, 183), (710, 185), (873, 177), (327, 73), (941, 138), (35, -117), (223, -103), (452, 57), (125, -131), (459, 136), (2, 200), (364, -23), (222, 84), (220, -12), (119, -92), (900, 67), (477, 113), (6, 0)]),
  ([-34, 170, 38, 182, -119, 18, -84, 142], [(194, -147), (212, -29), (1, 94), (195, -148), (316, -33), (343, 133), (780, 140), (2, 200), (197, -156), (438, -42), (166, -19), (349, -93), (720, 89), (0, 51), (107, -5), (498, -85), (578, -183), (726, 184), (872, 173), (19, 0)]),
  ([142, 178, -172, 147, 199], [(105, -37), (2, 200), (208, -44), (0, 51), (90, -2), (1083, 192), (1097, 17), (120, -118), (412, -38), (1098, -170), (479, 167), (229, -195), (830, 194), (104, -29), (1, 94), (166, -19), (63, -8), (107, -5), (327, 73), (226, -134), (122, -182), (117, -85), (50, -18), (372, -27), (81, -23), (332, 188), (529, 106), (552, 119), (222, 84), (1099, -34), (82, -30), (9, -141), (493, -70), (501, 60), (506, 173), (19, -140), (174, -20), (74, -12), (478, 131), (533, 67), (93, -11), (118, -88), (504, 137), (605, 148), (1081, -176), (466, 0)]),
  ([34, -17, -172, 147, -142, 199], [(156, -31), (226, -134), (82, -30), (790, 141), (2, 200), (206, -35), (229, -195), (817, 152), (0, 51), (116, -82), (255, -18), (117, -85), (961, 119), (9, 0)]),
  ([170, -30, 32, -142, -192, -17, 195], [(0, 51), (90, -2), (107, -5), (120, -118), (412, -38), (374, 70), (497, 177), (117, -85), (116, -82), (255, -18), (3, 108), (11, -182), (363, -23), (332, 188), (529, 106), (552, 119), (7, -136), (234, -57), (65, -8), (92, -7), (452, 103), (209, -16), (204, -42), (222, 84), (326, -183), (686, 181), (32, -109), (468, 0)]),
  ([-177, -119, -34, -84, 16], [(3, 108), (92, -7), (7, -136), (344, -87), (458, 117), (1, 94), (196, -149), (292, -32), (0, 51), (91, -4), (445, 59), (599, 138), (35, 0)]),
  ([-119, 16, -192, -142, 38, 182, 12, 141, -34, -84], [(3, 108), (92, -7), (363, -23), (204, -42), (874, 188), (1103, -177), (531, 113), (145, -18), (404, 93), (1, 94), (174, -20), (347, -92), (662, -185), (716, 183), (6, -136), (344, -87), (165, -14), (652, 73), (109, -8), (507, 173), (29, -117), (458, 0)]),
  ([178, 147, -172, 199], [(0, 51), (90, -2), (1097, 17), (1100, 142), (1101, 34), (51, 30), (107, -5), (43, -16), (1083, 192), (2, 200), (208, -44), (87, -38), (3, 108), (11, -182), (1, 94), (174, -20), (74, -12), (128, -141), (222, 84), (1104, -119), (225, -106), (372, -27), (81, -23), (374, 70), (490, 113), (166, -19), (71, -32), (130, -195), (1102, 170), (227, 183), (6, -136), (234, -57), (63, -8), (92, -7), (453, 167), (683, 117), (29, -173), (469, 0)]),
  ([-142, -34, -172, 27, 119, 147, -192], [(0, 51), (90, -2), (2, 200), (206, -35), (14, -118), (402, -152), (3, 108), (11, -182), (403, -195), (817, 30), (363, -23), (196, -149), (261, -18), (404, 93), (711, 121), (774, 113), (743, 183), (6, -136), (234, -57), (741, 17), (1, 94), (166, -19), (63, -8), (92, -7), (453, 167), (892, 117), (29, -173), (469, 0)]),
  ([-17, -117, 142, 145, -185, 147], [(331, 177), (1, 94), (327, 73), (0, 51), (224, -131), (265, -31), (226, -134), (941, 138), (35, 0)]),
  ([-117, 182, 148, 32, 147, -192, -178, -172, 142, 145, -185], [(1042, -139), (28, -137), (0, 51), (3, 108), (10, -146), (893, 34), (1107, -17), (54, -30), (403, -195), (797, -197), (907, 136), (188, -27), (741, 118), (12, 0)]),
  ([117, -198, -178, 27, 119, -34], [(0, 51), (91, -4), (2, 200), (206, -35), (401, -151), (405, -153), (197, -156), (902, -84), (3, 108), (102, -22), (756, 120), (755, -105), (993, 59), (892, 118), (12, -136), (344, -87), (446, 16), (407, 185), (904, -133), (266, -31), (542, 138), (26, -176), (325, 0)]),
  ([-34, 119, 27, -178, -172], [(1, 94), (351, 143), (194, -147), (2, 200), (408, 192), (1106, -142), (288, -9), (144, -13), (195, -148), (316, -33), (647, 198), (1109, 117), (196, -149), (292, -32), (28, -137), (192, -145), (349, -93), (174, -20), (643, 185), (1107, -17), (54, -30), (795, 141), (34, -174), (161, -39), (346, -88), (166, -19), (1108, 182), (689, 184), (337, -18), (165, -14), (654, 74), (564, 89), (3, 108), (4, -183), (565, 0)]),
  ([119, 147, -172, 199], [(2, 200), (372, -27), (1105, 178), (1110, -34), (1083, 192), (745, 156), (748, 18), (204, -42), (751, -183), (161, -39), (877, 189), (0, 51), (107, -5), (1031, -54), (3, 108), (10, -146), (750, -182), (851, -170), (981, 106), (258, 118), (978, 149), (339, 142), (14, 0)]),
  ([-142, 147, -172, 199], [(1111, 119), (2, 200), (372, -27), (14, -118), (1083, 192), (3, 108), (11, -182), (741, 17), (0, 51), (90, -2), (43, -16), (412, -38), (1, 94), (174, -20), (74, -12), (9, -141), (1101, 34), (222, 84), (1104, 0)]),
  ([-17, -178, -119, 142, 147, 199, 141], [(144, -13), (226, -134), (229, -195), (976, 30), (237, -70), (0, 51), (107, -5), (1, 94), (118, -88), (297, -12), (330, -149), (978, 34), (222, 84), (117, -85), (209, -16), (1103, -177), (486, -170), (567, 0)]),
  ([-34, -119, 40, 141, 17, 142], [(1, 94), (166, -19), (347, -92), (718, 88), (110, -8), (0, 51), (195, -148), (316, -33), (890, 140), (19, -173), (107, -5), (174, -20), (349, -93), (690, -85), (502, 60), (146, -18), (707, 118), (24, -174), (608, 0)]),
  ([147, -172, 199], [(1105, 178), (1111, 119), (1112, -142), (9, -141), (1113, -17), (1028, -83), (3, 108), (10, -146), (171, -40), (1114, -34), (697, -85), (931, -134), (2, 200), (208, -44), (824, -195), (976, 30), (1035, -135), (825, -196), (977, 31), (0, 51), (107, -5), (53, 0)]),
  ([142, -147, 113, 199], [(3, 108), (92, -7), (0, 51), (107, -5), (2, 200), (147, -18), (1083, 192), (204, -42), (717, 183), (4, -141), (5, -177), (1017, 12), (219, -134), (577, 85), (157, -31), (47, -13), (208, -44), (794, 196), (591, 178), (10, -146), (494, 30), (372, -27), (1, 94), (174, -20), (74, -17), (206, -35), (194, -34), (820, 156), (740, 118), (12, -136), (234, -57), (90, -2), (700, -182), (423, -41), (76, -38), (297, 88), (703, 184), (872, 173), (17, -112), (217, -103), (452, 0)]),
  ([-172, 199], [(2, 200), (372, -27), (1115, 147), (8, -113), (1116, 142), (14, -118), (1083, 192), (3, 108), (11, -182), (363, -23), (194, -34), (745, 156), (775, 152), (1, 94), (174, -20), (1029, -104), (947, -92), (774, -121), (178, -33), (147, -18), (204, -42), (717, 183), (4, -141), (377, -30), (749, -146), (804, -149), (962, 0)]),
  ([-198, 177, 141, 195], [(182, -33), (301, -12), (678, 0)]),
  ([-147, -118, 33, 199, 195, 146, 17], [(3, 108), (92, -7), (194, -34), (700, -182), (1082, 192), (204, -42), (147, -18), (708, 85), (702, 183), (4, -141), (1045, -144), (5, -177), (1118, -198), (2, 200), (208, -44), (808, -149), (950, -92), (1, 94), (991, 197), (1037, -62), (1117, -172), (996, 136), (6, -113), (523, 12), (157, -31), (794, 196), (254, -13), (12, -178), (792, 142), (174, -20), (1044, -95), (974, 93), (880, -185), (650, 41), (49, 38), (241, -57), (0, 51), (90, -2), (1047, -97), (986, 88), (110, -8), (699, 156), (813, 155), (376, -30), (505, 137), (16, -112), (217, -103), (452, 0)]),
  ([198, 141, 17, -142, 199], [(3, 108), (92, -7), (2, 200), (208, -44), (178, -33), (822, -195), (951, -92), (1, 94), (174, -20), (370, -26), (206, -35), (819, 155), (808, -149), (676, 121), (728, 118), (991, 197), (170, -32), (1117, -172), (619, 136), (261, -18), (1083, 192), (204, -42), (143, -13), (642, 93), (706, 85), (11, -182), (715, 183), (6, -113), (523, 12), (12, -178), (671, -185), (650, 41), (49, 38), (241, -57), (0, 51), (90, -2), (281, -8), (692, -146), (1119, -147), (238, -30), (166, -19), (718, 88), (505, 137), (16, -112), (217, -103), (452, 0)]),
  ([141, 17, 199, -142], [(0, 51), (107, -5), (1120, 198), (187, -41), (411, -38), (3, 108), (11, -182), (1083, 192), (204, -42), (838, -195), (863, 177), (1030, -132), (957, 30), (2, 200), (372, -27), (741, 118), (178, -33), (705, -146), (1119, -147), (238, -85), (868, 185), (90, -2), (45, -29), (208, -44), (233, 133), (156, -31), (126, -134), (489, -170), (590, -196), (781, 194), (92, -7), (1022, -56), (1117, -172), (913, 136), (12, -178), (340, -18), (520, 106), (7, -119), (552, 0)])
]

private lemma chanSub1_batch2_valid : verifyRUPBatch chanSub1DB1 chanSub1Batch2 = true := by
  decide

private def chanSub1DB2 : ClauseDB := pushBatch chanSub1DB1 chanSub1Batch2

private def chanSub1Batch3 : List (List Int × List (Nat × Int)) :=
[
  ([17, -142, 199], [(2, 200), (372, -27), (1083, 192), (3, 108), (11, -182), (741, 118), (0, 51), (107, -5), (1026, -52), (204, -42), (1121, 141), (4, -183), (702, -85), (958, 106), (894, 181), (39, -110), (216, -8), (32, -109), (167, -25), (481, 60), (606, 0)]),
  ([-141, 195, 18, -84, 199, 38], [(3, 108), (4, -183), (214, -37), (2, 200), (208, -44), (99, -16), (128, -30), (789, -146), (1082, 192), (204, -42), (686, 181), (843, -182), (826, 167), (830, 194), (92, -7), (1022, -56), (1117, -172), (913, 136), (114, -12), (517, 177), (372, -27), (743, 119), (7, 0)]),
  ([-177, -142, 199], [(0, 51), (90, -2), (107, -5), (1122, 17), (3, 108), (5, -147), (226, -134), (143, -13), (566, 70), (229, -195), (50, -18), (222, 84), (133, -38), (1123, -141), (493, 30), (117, -85), (568, 93), (330, -149), (714, 34), (43, -16), (1103, -119), (225, -106), (2, 200), (372, -27), (81, -23), (490, 113), (1, 94), (327, 73), (291, -32), (1083, 192), (1102, 170), (227, 183), (6, -136), (234, -57), (166, -19), (63, -8), (683, 117), (35, -138), (236, -60), (467, 0)]),
  ([-142, 199], [(178, -33), (1122, 17), (1, 94), (174, -20), (74, -12), (1124, -177), (1083, 192), (120, -118), (412, -38), (229, -195), (517, -141), (678, -198), (2, 200), (208, -44), (327, 73), (632, 143), (807, 197), (3, 108), (92, -7), (1037, -62), (1117, -172), (996, 136), (372, -27), (81, -23), (332, 188), (531, 113), (0, 51), (107, -5), (50, -18), (204, -42), (143, -13), (639, 70), (119, -92), (641, 93), (331, -185), (716, 183), (6, 0)]),
  ([-17, 177, 199, 141], [(3, 108), (92, -7), (1117, -172), (0, 51), (222, 84), (121, -146), (1082, 192), (120, -118), (412, -38), (229, -195), (2, 200), (208, -44), (1, 94), (119, -92), (281, -8), (327, 73), (507, 173), (841, 197), (1037, -62), (996, 136), (118, -88), (297, -12), (1017, 113), (6, -183), (214, -37), (90, -2), (603, 57), (443, 167), (472, 67), (93, -11), (107, -5), (117, -85), (116, -82), (255, -18), (227, -170), (497, -70), (511, 106), (552, 119), (19, -140), (457, 72), (462, 176), (166, -19), (499, -134), (122, -182), (1125, -142), (1099, -34), (82, -30), (501, 60), (492, 137), (605, 148), (1081, 0)]),
  ([183, -121, -118, 198, 199, 195], [(0, 51), (91, -4), (107, -5), (1083, 192), (204, -42), (2, 200), (208, -44), (879, -182), (934, -134), (1, 94), (166, -19), (120, -17), (951, -92), (718, 88), (1026, -52), (1050, -186), (925, -85), (942, 60), (894, 181), (174, -20), (1049, -100), (880, -185), (911, 91), (95, -11), (886, -196), (991, 197), (173, -40), (1028, -83), (935, -170), (895, 194), (1085, -41), (626, 176), (26, -138), (556, 31), (416, -39), (559, 174), (24, -140), (267, -69), (170, -32), (1031, -54), (922, -70), (975, -178), (1059, -119), (306, -13), (538, 0)]),
  ([195, 177, 141, 199], [(1083, 192), (1, 94), (174, -20), (1049, -100), (204, -42), (2, 200), (208, -44), (1118, -198), (880, -185), (1013, 121), (1126, -17), (1047, -97), (879, -182), (1011, 118), (1127, 183), (273, -31), (1125, -142), (253, -13), (991, 197), (3, 108), (92, -7), (1037, -62), (1117, -172), (996, 136), (12, -178), (591, -196), (148, -18), (581, 93), (582, 147), (794, 0)]),
  ([177, 141, 199], [(3, 108), (92, -7), (0, 51), (1128, 195), (130, -30), (1030, -132), (394, -33), (1125, -142), (783, -134), (888, 131), (103, -29), (534, 12), (107, -5), (1026, -52), (963, 170), (220, 178), (10, -146), (210, -16), (1, 94), (165, -14), (62, -8), (297, 88), (494, -85), (502, 60), (504, 137), (28, -117), (458, 87), (167, -25), (890, 140), (136, -38), (1083, 192), (204, -42), (838, 182), (25, -110), (606, 109), (30, -145), (460, 136), (2, 200), (372, -27), (90, -2), (1126, -17), (474, 82), (682, 118), (12, 0)]),
  ([183, 30, 141, -182, 199, 110, 134, -170, -185, 39], [(0, 51), (107, -5), (3, 108), (493, -70), (308, -13), (550, 178), (10, -146), (494, -85), (554, 18), (102, -22), (2, 200), (207, -43), (200, -42), (853, -196), (882, 189), (152, -24), (753, 105), (317, -33), (1, 94), (165, -14), (1129, 177), (115, -12), (510, -92), (652, 73), (656, 143), (803, 137), (28, -117), (256, 0)]),
  ([-195, 70, 134, -140, 199, 141, -185, 39], [(1, 94), (166, -19), (229, -17), (0, 51), (107, -5), (130, -30), (136, -38), (203, -42), (838, 182), (25, -110), (532, 170), (1130, 183), (273, -31), (3, 108), (1129, 177), (5, -147), (558, -85), (148, -18), (575, -93), (687, -92), (718, 88), (1026, -52), (167, -25), (18, -109), (1041, -111), (914, -60), (942, 0)]),
  ([-198, 141, 199], [(0, 51), (90, -2), (1129, 177), (107, -5), (1026, -52), (115, -12), (182, -33), (1125, -142), (631, -70), (956, 170), (1028, -83), (1027, -68), (930, -134), (890, 140), (187, -41), (1083, 192), (204, -42), (869, 185), (418, -39), (1131, -195), (272, -31), (3, 108), (5, -147), (558, -85), (411, -38), (2, 200), (208, -44), (843, -182), (935, 17), (1, 94), (988, 138), (35, -117), (223, -103), (364, -23), (1098, 178), (1113, -119), (225, -106), (475, 0)]),
  ([141, 199], [(1, 94), (174, -20), (1129, 177), (115, -12), (1132, -198), (634, 33), (3, 108), (5, -147), (315, -93), (1083, 192), (204, -42), (183, -41), (2, 200), (208, -44), (870, -185), (878, 191), (1044, -95), (1005, 121), (991, 197), (92, -7), (1037, -62), (1117, -172), (996, 136), (7, -119), (306, -13), (133, -38), (239, -30), (516, 195), (838, 182), (13, -114), (664, 0)]),
  ([185, -182, 199], [(1, 94), (174, -20), (200, -42), (739, -149), (1133, 141), (177, -33), (3, 108), (11, -142), (669, -93), (2, 200), (1019, 121), (293, -40), (208, -44), (166, -19), (727, 184), (860, 197), (170, -32), (92, -7), (1117, -172), (619, 136), (13, -114), (664, 13), (0, 51), (91, -4), (41, -11), (670, 155), (383, -31), (165, -14), (657, 143), (798, 138), (23, -112), (659, 91), (667, 140), (134, -38), (90, -2), (338, -18), (731, 119), (7, -177), (251, -170), (479, 167), (834, 173), (19, 0)]),
  ([-182, 199], [(0, 51), (107, -5), (1134, 185), (3, 108), (11, -142), (200, -42), (1133, 141), (4, -183), (1050, -186), (979, -147), (2, 200), (208, -44), (886, -196), (1003, 31), (186, -41), (870, 198), (308, -13), (1043, -78), (1007, 178), (372, -27), (10, -146), (271, -85), (134, -38), (843, 195), (381, 170), (554, 18), (146, -119), (122, -17), (700, 34), (1109, 117), (28, -137), (269, -60), (1, 94), (166, -19), (68, -9), (34, -174), (546, 0)]),
  ([199], [(0, 51), (91, -4), (1133, 141), (1083, 192), (204, -42), (1135, -182), (3, 108), (4, -183), (934, -134), (1125, -142), (1052, -160), (954, 31), (107, -5), (1050, -186), (925, -85), (128, -30), (1030, -132), (2, 200), (208, -44), (885, -195), (936, -170), (1010, 106), (894, 181), (39, -110), (216, -8), (167, -25), (886, -196), (895, 194), (92, -7), (1022, -56), (1117, -172), (913, 136), (153, -133), (286, -9), (545, 60), (606, 109), (1055, -201), (955, 198), (384, 178), (30, -145), (268, -84), (910, 87), (100, -16), (368, -24), (379, 59), (541, 105), (168, -32), (155, -138), (607, 137), (28, -117), (447, 0)]),
  ([-185, 39, 183, 182], [(1136, 199), (198, -34), (3, 108), (186, -41), (865, 178), (10, -146), (747, 17), (378, -30), (810, 195), (0, 51), (107, -5), (1026, -52), (203, -42), (851, -170), (963, 134), (413, -38), (844, 177), (5, -147), (226, 0)]),
  ([142, 110, 182, -198, 183], [(1, 94), (418, -39), (1137, -185), (293, -40), (165, -14), (187, -41), (658, 179), (1136, 199), (205, -42), (852, -178), (858, 174), (0, 51), (107, -5), (1031, -54), (851, -170), (968, 60), (108, -8), (864, -177), (891, 176), (182, -33), (386, -31), (174, -20), (680, 149), (805, 147), (20, -109), (3, 108), (167, -25), (606, 0)]),
  ([-70, 183, 182], [(3, 108), (1136, 199), (205, -42), (922, 185), (1137, 39), (277, 177), (420, 147), (5, 0)]),
  ([-110, -149, 30, -181, -176], [(1, 94), (174, -20), (27, -146), (300, -12), (39, -141), (515, -92), (661, 0)]),
  ([183, -198, 182], [(0, 51), (1136, 199), (205, -42), (894, 181), (1, 94), (107, -5), (1139, -70), (1050, -186), (925, -85), (985, 60), (108, -8), (3, 108), (167, -25), (174, -20), (1044, -95), (1057, -207), (940, -170), (1001, -185), (1008, 149), (378, -30), (106, -37), (187, -41), (829, 176), (1140, -110), (606, 109), (1138, 142), (32, 0)]),
  ([185, -183, 30, -198], [(3, 108), (182, -33), (4, -141), (1, 94), (174, -20), (680, 149), (804, 146), (162, -39), (187, -41), (849, 178), (10, 0)]),
  ([137, -181, 12, -115, -134, 32, 33, 30, 141], [(1, 94), (165, -14), (514, -73), (653, 113), (782, 138), (38, 0)]),
  ([-181, 110, -93, -170, -183, 12, -134, 33, 30, -70, -142], [(3, 108), (167, -25), (32, -109), (918, 115), (175, -26), (932, 154), (169, -32), (4, -141), (1143, 137), (16, -112), (102, -22), (141, -13), (33, -114), (645, 121), (770, 117), (0, 51), (107, -5), (1041, -111), (914, -60), (112, -8), (482, 173), (29, 0)]),
  ([-137, 27, 147, -140, -142, 26, 33, -170, 60, -183], [(148, -18), (0, 51), (107, -5), (112, -8), (482, 173), (19, -119), (143, -13), (570, 93), (1, 94), (174, -20), (96, -11), (16, -112), (3, 108), (102, -22), (29, -117), (464, -91), (659, -121), (711, 0)]),
  ([110, -142, 12, 33, 147, -183, -170, -70, -134, -146, 182, -93], [(121, -17), (201, -42), (705, 199), (126, -30), (1144, -181), (373, -29), (3, 108), (167, -25), (4, -141), (524, 92), (704, 185), (296, -11), (0, 51), (90, -2), (1025, -48), (701, -82), (946, 67), (622, 140), (18, -109), (932, 154), (169, -32), (959, 131), (107, -5), (489, 85), (924, 120), (189, -27), (918, 115), (175, -26), (1041, -111), (914, -60), (1145, -137), (779, 136), (1051, -126), (927, -106), (358, -23), (490, 113), (6, 0)]),
  ([-149, -198, 182], [(3, 108), (1141, 183), (4, -141), (330, -17), (411, -38), (162, -39), (845, 170), (196, -34), (1136, 199), (747, 146), (10, -178), (220, -12), (524, 92), (528, 177), (5, -147), (307, -13), (148, -18), (384, -31), (581, 93), (582, 142), (180, -33), (0, 51), (107, -5), (550, 70), (709, 85), (558, 134), (1146, 110), (37, -145), (295, -11), (27, -176), (187, -41), (625, -69), (637, 91), (91, -4), (1021, -50), (378, -30), (1142, 185), (325, -16), (685, -84), (908, 0)]),
  ([-198, 182], [(0, 51), (107, -5), (1, 94), (174, -20), (1147, -149), (182, -33), (3, 108), (1141, 183), (4, -141), (668, -92), (680, 185), (730, 17), (187, -41), (411, -38), (861, 177), (5, -147), (226, -134), (1136, 199), (378, -30), (493, -70), (165, -14), (657, 143), (74, -12), (90, -2), (478, 131), (533, 67), (102, -22), (1024, -102), (292, -32), (795, 137), (16, -112), (896, 103), (43, -16), (1023, -81), (116, -82), (898, 117), (35, -138), (305, -13), (162, -39), (845, 170), (28, -178), (550, 0)]),
  ([142, -146, -38, -183, 198, 33], [(0, 51), (90, -2), (107, -5), (3, 108), (10, -178), (245, -70), (2, 200), (136, -195), (364, -23), (4, -141), (890, 140), (18, -109), (167, -25), (129, -30), (414, 152), (785, 155), (783, -134), (1004, 106), (760, 110), (27, -176), (242, -67), (248, -13), (548, 114), (15, -172), (241, -57), (470, 12), (1, 94), (165, -14), (62, -8), (96, -11), (102, -22), (752, 103), (440, 112), (22, -174), (244, -60), (467, 0)]),
  ([109, -142, 173, 40, 23, 188, -184], [(3, 108), (92, -7), (11, -182), (285, -8), (593, 57), (601, 172), (167, -25), (1, 94), (166, -19), (617, 88), (618, 120), (767, 118), (14, 0)]),
  ([33, -183, 182], [(201, -42), (3, 108), (4, -141), (1133, 199), (378, -30), (1148, -198), (786, -195), (875, 38), (83, -17), (198, -34), (810, 146), (1149, 142), (132, -173), (143, -13), (10, -178), (651, 41), (1, 94), (165, -14), (72, -40), (2, 200), (207, -43), (85, -23), (135, -188), (322, 184), (1150, 109), (32, -181), (243, -82), (0, 51), (90, -2), (245, -70), (639, 12), (18, -140), (218, -131), (518, 0)]),
  ([-110, -146, 41, -183], [(162, -39), (3, 108), (10, -178), (27, -176), (848, -169), (323, -16), (0, 51), (891, 177), (37, -145), (193, -34), (148, -18), (91, -4), (574, 84), (5, -147), (685, 0)]),
  ([147, -146, -33, -183], [(148, -18), (315, -93), (3, 108), (10, -178), (581, 13), (0, 51), (91, -4), (41, -11), (2, 200), (182, -198), (370, -26), (92, -7), (1, 94), (165, -14), (67, -9), (422, -41), (1152, -110), (594, 59), (142, -74), (595, 72), (304, -115), (621, 112), (77, -24), (162, -39), (400, 191), (866, 189), (585, 174), (22, 0)])
]

private lemma chanSub1_batch3_valid : verifyRUPBatch chanSub1DB2 chanSub1Batch3 = true := by
  decide

private def chanSub1DB3 : ClauseDB := pushBatch chanSub1DB2 chanSub1Batch3

private def chanSub1Batch4 : List (List Int × List (Nat × Int)) :=
[
  ([-146, -109, -33, -183], [(0, 51), (180, -149), (221, -12), (3, 108), (1153, 147), (5, -177), (2, 200), (181, -155), (426, -41), (20, -176), (635, -67), (1027, -68), (10, -178), (636, -70), (887, 0)]),
  ([-109, -183, 182], [(3, 108), (92, -7), (1151, 33), (4, -141), (1133, 199), (378, -30), (48, -12), (2, 200), (206, -35), (86, -26), (0, 51), (90, -2), (1, 94), (174, -20), (1154, -146), (313, -92), (399, 185), (730, 17), (410, -38), (208, -44), (89, -41), (79, -34), (810, 195), (1148, -198), (837, 177), (5, -147), (226, -134), (311, -70), (470, 67), (165, -14), (70, -32), (316, 148), (796, 137), (16, -112), (630, 113), (6, -136), (310, -72), (93, -11), (456, 0)]),
  ([146, 18, 109, 141, 182, -33], [(1, 94), (174, -20), (313, -92), (1133, 199), (399, 185), (730, 17), (0, 51), (90, -2), (43, -16), (179, -143), (351, -34), (222, 84), (3, 108), (410, -38), (2, 200), (181, -155), (426, -41), (378, -30), (810, 195), (182, -198), (837, 177), (5, -147), (685, 145), (281, -8), (167, -25), (107, -5), (180, -149), (292, -32), (316, 148), (796, 137), (165, -14), (1040, -75), (945, 73), (226, -134), (311, -70), (501, 60), (606, 110), (37, 0)]),
  ([-183, 182], [(148, -18), (1155, -109), (3, 108), (4, -141), (1151, 33), (1156, 146), (1153, 147), (180, -149), (252, -13), (221, -12), (5, -177), (2, 200), (208, -44), (89, -41), (10, -178), (636, -70), (162, -39), (400, 191), (866, 189), (152, -24), (587, 114), (638, 113), (0, 51), (107, -5), (1026, -52), (361, -23), (167, -25), (1152, -110), (760, -106), (952, 0)]),
  ([110, 26, -181, -60, -155, -134, 70, 31], [(0, 51), (107, -5), (108, -8), (3, 108), (167, -25), (606, 109), (32, -142), (365, -24), (555, 106), (219, -12), (1027, -68), (926, 113), (181, -33), (806, 153), (137, -9), (1032, -61), (980, 138), (38, 0)]),
  ([182], [(0, 51), (90, -2), (107, -5), (1157, -183), (1139, -70), (1136, 199), (205, -42), (1050, -186), (925, -85), (1057, -207), (940, -170), (1015, 134), (894, 181), (2, 200), (1148, -198), (370, -26), (1, 94), (985, 60), (206, -35), (392, -33), (819, 155), (386, -31), (1158, 110), (39, -141), (485, 12), (198, -34), (814, 149), (330, -17), (488, 146), (137, -9), (1001, -185), (1056, -206), (1016, 41), (165, -14), (72, -40), (250, -13), (547, 74), (185, -179), (610, 174), (22, -112), (217, -103), (360, -23), (3, 108), (92, -7), (452, 57), (549, 142), (32, -109), (476, 0)]),
  ([33, -110], [(1136, 199), (0, 51), (91, -4), (1159, 182), (200, -42), (25, -140), (3, 108), (11, -142), (890, 141), (39, -181), (4, -183), (1050, -186), (901, -84), (1053, -162), (903, -133), (1057, -207), (905, -169), (1014, 0)]),
  ([147, -69, -185, 183, -109, 149], [(1, 94), (174, -20), (1136, 199), (198, -34), (94, -11), (140, -13), (3, 108), (1159, 182), (11, -142), (386, -31), (572, -93), (620, 91), (734, 145), (666, 178), (30, 0)]),
  ([181, -109, -185, 41, 183, 149], [(0, 51), (91, -4), (203, -42), (1050, -186), (901, -84), (1057, -207), (905, -169), (1000, 69), (1161, 147), (20, -176), (325, -16), (894, 182), (1135, 199), (1014, 133), (448, 145), (275, -39), (544, 178), (30, 0)]),
  ([-147, -181, -109, -33], [(0, 51), (90, -2), (2, 200), (181, -155), (426, -41), (20, -176), (3, 108), (5, -177), (182, -198), (899, -131), (106, -37), (829, 185), (208, -44), (391, -194), (394, -195), (897, -67), (827, -167), (999, 82), (891, 178), (10, -146), (211, -29), (30, -145), (441, 0)]),
  ([-109, 183, -33], [(0, 51), (91, -4), (177, -141), (1133, 199), (399, 185), (2, 200), (181, -155), (426, -41), (180, -149), (1162, 181), (1163, -147), (1161, -69), (386, -31), (57, -13), (1, 94), (174, -20), (315, -93), (733, 18), (3, 108), (666, 178), (10, -146), (259, -134), (311, -70), (538, 0)]),
  ([147, 183, -110], [(149, -24), (1, 94), (174, -20), (1160, 33), (315, -93), (1136, 199), (399, 185), (733, 18), (146, -119), (58, -27), (3, 108), (102, -22), (386, -31), (57, -13), (2, 200), (206, -35), (86, -26), (0, 51), (91, -4), (417, -39), (208, -44), (89, -41), (79, -34), (812, 196), (182, -198), (850, 178), (10, -146), (259, -134), (311, -70), (538, 69), (1159, 182), (165, -14), (70, -32), (316, 148), (799, 138), (23, -112), (644, 114), (761, 105), (764, 117), (390, -151), (757, 154), (279, -8), (1038, -63), (1164, -109), (995, 137), (28, 0)]),
  ([-178, 109, 23, 195, -148], [(1159, 182), (122, -17), (3, 108), (10, -146), (527, 30), (92, -7), (284, -8), (593, 57), (1, 94), (166, -19), (719, 88), (1029, -104), (943, 118), (12, -136), (234, 0)]),
  ([183, -110], [(0, 51), (91, -4), (1165, 147), (1160, 33), (180, -149), (252, -13), (1164, -109), (2, 200), (208, -44), (89, -41), (3, 108), (5, -177), (1159, 182), (134, -38), (400, 191), (862, 188), (124, -23), (394, -195), (1, 94), (316, 148), (1166, -178), (395, 93), (573, 39), (159, -169), (46, -37), (92, -7), (649, -70), (1033, -71), (889, 69), (206, -35), (86, -26), (675, 114), (13, -136), (310, -72), (444, 59), (450, 172), (167, -25), (165, -14), (596, 115), (766, 113), (8, 0)]),
  ([-147, 178, -60, 9, 198, 41, 109, 92, -185, -191], [(1, 94), (174, -20), (3, 108), (5, -177), (662, 12), (102, -22), (361, -23), (752, 103), (331, -17), (730, 182), (915, 179), (157, -31), (410, -38), (835, -170), (837, -195), (973, -142), (2, 200), (208, -44), (884, -196), (992, 138), (23, -112), (217, 0)]),
  ([178, 109, -110], [(1167, 183), (148, -18), (1160, 33), (138, -9), (1, 94), (316, 148), (2, 200), (208, -44), (89, -41), (1152, -146), (284, -8), (609, 60), (182, -198), (313, -92), (1136, 199), (399, 185), (400, 191), (1168, -147), (315, -93), (581, 13), (1159, 182), (0, 51), (107, -5), (1026, -52), (122, -17), (174, -20), (690, -85), (960, 170), (79, -34), (893, 145), (37, -177), (251, 0)]),
  ([147, 109, -110], [(1169, 178), (1160, 33), (2, 200), (400, 191), (0, 51), (1, 94), (174, -20), (79, -34), (3, 108), (10, -146), (893, 145), (37, -177), (361, -23), (394, -195), (316, 148), (1166, 0)]),
  ([109, -110], [(1159, 182), (122, -17), (1160, 33), (3, 108), (1169, 178), (10, -146), (313, -92), (1170, 147), (5, -177), (525, 12), (394, -195), (1, 94), (316, 148), (1166, 23), (2, 200), (206, -35), (86, -26), (75, 0)]),
  ([-147, -109, -33], [(1159, 182), (122, -17), (0, 51), (90, -2), (2, 200), (181, -155), (426, -41), (20, -176), (3, 108), (5, -177), (182, -198), (899, -131), (394, -195), (177, -141), (1128, 199), (1163, -181), (373, -29), (891, 178), (30, -145), (441, -82), (391, -194), (442, -167), (519, 0)]),
  ([-110], [(0, 51), (107, -5), (1159, 182), (122, -17), (1028, -83), (1160, 33), (2, 200), (208, -44), (89, -41), (1167, 183), (1152, -146), (313, -92), (1, 94), (174, -20), (1171, 109), (1172, -147), (315, -93), (690, -85), (916, -70), (1026, -52), (960, 170), (79, -34), (893, 145), (30, -178), (220, -12), (37, -177), (486, 0)]),
  ([-33, 178, -109, 177, 147], [(1164, 183), (148, -18), (396, -196), (583, 31), (111, -8), (1, 94), (315, -93), (287, -9), (1173, -110), (604, 60), (0, 51), (2, 200), (181, -155), (426, -41), (891, 176), (166, -19), (720, 89), (400, 191), (366, -24), (1034, -107), (966, 119), (21, -137), (269, 0)]),
  ([-170, 33, 177, 178], [(3, 108), (220, -12), (0, 51), (107, -5), (486, 70), (1159, 182), (11, -142), (631, 141), (1, 94), (174, -20), (636, 41), (186, -185), (80, -42), (251, -13), (1136, 199), (425, 149), (665, 93), (737, 183), (4, 0)]),
  ([-178, 147, -109], [(0, 51), (30, -145), (3, 108), (10, -146), (893, 34), (1136, 199), (198, 0)]),
  ([-183, 147, -109], [(0, 51), (91, -4), (148, -18), (18, -140), (3, 108), (4, -141), (1155, 182), (11, -142), (890, 33), (315, -93), (1176, -178), (581, 13), (1, 94), (165, -14), (70, -32), (1174, 177), (182, -198), (239, -30), (316, 148), (1153, -146), (796, 137), (16, -112), (249, -105), (2, 200), (206, -35), (86, -26), (77, -24), (92, -7), (455, 59), (1173, -110), (541, 0)]),
  ([147, -109], [(1136, 199), (198, -34), (1177, -183), (386, -31), (812, 196), (1, 94), (174, -20), (1035, -135), (3, 108), (1159, 182), (11, -142), (969, -93), (811, -149), (200, -42), (420, -39), (1176, -178), (876, -185), (984, 0)]),
  ([178, -109], [(3, 108), (92, -7), (0, 51), (1178, 147), (20, -176), (5, -177), (891, 41), (123, -23), (1172, -33), (1159, 182), (11, -142), (157, -31), (2, 200), (426, 155), (806, 153), (151, -24), (1173, -110), (759, 106), (134, -38), (49, -12), (1027, -68), (1175, -170), (319, -70), (926, 113), (8, -172), (318, -72), (213, -37), (42, -11), (456, 112), (1, 94), (165, -14), (72, -40), (90, -2), (470, 67), (439, 57), (601, 173), (17, 0)]),
  ([-109], [(1159, 182), (134, -38), (1136, 199), (1179, 178), (30, -145), (409, -37), (1178, 147), (20, -176), (184, -41), (3, 108), (5, -177), (827, -167), (831, 181), (0, 51), (90, -2), (1020, -47), (122, -17), (10, -146), (194, -34), (696, -82), (909, 0)]),
  ([23, -176, -147, 32, -178, 12], [(1, 94), (165, -14), (144, -13), (3, 108), (1159, 182), (11, -142), (157, -31), (147, -18), (122, -17), (10, -146), (708, 85), (1029, -104), (20, -109), (167, -25), (1171, -110), (760, -106), (923, 118), (26, -138), (571, -74), (92, -7), (12, -136), (97, -11), (5, -177), (640, 70), (917, 113), (8, -172), (463, 72), (600, 143), (655, 0)]),
  ([82, 32, -147, -178, 12, -92], [(294, -11), (184, -41), (0, 51), (90, -2), (508, 67), (3, 108), (5, -177), (624, 176), (1181, 23), (230, 112), (167, -25), (64, -8), (2, 200), (207, -43), (85, -38), (107, -5), (10, -146), (313, -33), (1160, -110), (232, -60), (144, -13), (640, 70), (480, 73), (507, 173), (17, 0)]),
  ([-23, -154, -178, -82], [(231, 117), (358, 137), (28, 0)]),
  ([33, -147, -178], [(1, 94), (166, -19), (147, -18), (3, 108), (174, -20), (1159, 182), (122, -17), (144, -13), (11, -142), (580, 93), (646, 149), (10, -146), (729, 92), (113, -12), (184, -41), (5, -177), (134, -38), (647, 198), (863, 195), (130, -30), (515, 141), (4, -183), (161, -39), (0, 51), (107, -5), (708, 85), (494, 134), (167, -25), (1180, -109), (1160, -110), (932, 154), (169, -32), (1182, 82), (98, -16), (194, -34), (684, 145), (1051, -126), (927, -106), (1183, -23), (844, 170), (486, 70), (490, 113), (36, -174), (584, -89), (92, -7), (8, -172), (937, 190), (172, -40), (491, 118), (12, -136), (465, 87), (602, 184), (721, 0)]),
  ([-147, -178], [(1159, 182), (122, -17), (1184, 33), (3, 108), (10, -146), (313, -92), (5, -177), (525, 12), (1180, -109), (394, -195), (1, 94), (316, 148), (1166, 23), (2, 200), (206, -35), (86, -26), (75, 0)])
]

private lemma chanSub1_batch4_valid : verifyRUPBatch chanSub1DB3 chanSub1Batch4 = true := by
  decide

private def chanSub1DB4 : ClauseDB := pushBatch chanSub1DB3 chanSub1Batch4

private def chanSub1Batch5 : List (List Int × List (Nat × Int)) :=
[
  ([-178], [(3, 108), (1, 94), (0, 51), (107, -5), (1031, -54), (167, -25), (1180, -109), (1173, -110), (1041, -111), (914, -60), (1159, 182), (122, -17), (1028, -83), (10, -146), (1136, 199), (198, -34), (1185, -147), (697, -85), (931, -134), (967, -138), (11, -142), (988, 31), (985, 70), (270, 141), (386, 183), (4, 0)]),
  ([146, 177, 147], [(1, 94), (0, 51), (107, -5), (1031, -54), (3, 108), (167, -25), (1178, -109), (1173, -110), (1041, -111), (914, -60), (1159, 182), (122, -17), (1028, -83), (1136, 199), (198, -34), (697, -85), (931, -134), (967, -138), (11, -142), (988, 31), (1026, -52), (960, 170), (1186, -178), (1175, 33), (60, 13), (985, 70), (141, 0)]),
  ([-33, -146, 147], [(1, 94), (174, -20), (315, -93), (177, -141), (1133, 199), (3, 108), (10, -178), (396, -196), (342, -18), (399, 185), (1153, -183), (733, 0)]),
  ([177, 147], [(2, 200), (207, -43), (1159, 182), (134, -38), (1187, 146), (1188, -33), (1186, -178), (1175, -170), (0, 51), (107, -5), (3, 108), (167, -25), (1178, -109), (1173, -110), (1051, -126), (927, -106), (535, -188), (881, 195), (497, -70), (11, -142), (964, 13), (1026, -52), (963, 134), (1136, 199), (420, -39), (121, -17), (522, 85), (561, 183), (4, -141), (250, 0)]),
  ([-183, -146, 147], [(1153, -33), (3, 108), (1157, 182), (11, -142), (1189, 177), (115, -12), (4, -141), (634, 198), (10, -178), (679, 13), (121, -17), (524, 92), (633, 149), (805, 31), (78, 0)]),
  ([183, 147], [(1136, 199), (198, -34), (386, -31), (812, 196), (1, 94), (174, -20), (1035, -135), (3, 108), (1159, 182), (11, -142), (969, -93), (811, -149), (1189, 177), (183, -41), (1186, -178), (420, -39), (865, -185), (984, 0)]),
  ([147], [(1, 94), (0, 51), (107, -5), (1026, -52), (3, 108), (167, -25), (1178, -109), (1173, -110), (1041, -111), (914, -60), (1159, 182), (122, -17), (1028, -83), (1191, 183), (1190, -146), (1136, 199), (198, -34), (697, -85), (931, -134), (944, -137), (4, -141), (987, 30), (1031, -54), (967, -138), (11, -142), (988, 31), (53, 0)]),
  ([134], [(2, 200), (0, 51), (107, -5), (1026, -52), (1192, 147), (157, -31), (3, 108), (1159, 182), (11, -142), (557, -70), (167, -25), (1180, -109), (1173, -110), (1051, -126), (927, -106), (952, -113), (953, -141), (5, -177), (1017, 12), (1031, -54), (972, -114), (1186, -178), (1018, 13), (47, 0)]),
  ([141], [(1193, 134), (126, -30), (3, 108), (1159, 182), (11, -142), (219, -12), (1192, 147), (5, -177), (534, -195), (2, 200), (208, -44), (154, -31), (250, -13), (1186, -178), (591, -196), (787, 0)]),
  ([], [(0, 51), (107, -5), (1194, 141), (177, -33), (3, 108), (1192, 147), (5, -177), (1186, -178), (1175, -170), (1159, 182), (134, -38), (497, -70), (1193, 134), (11, -142), (549, 13), (114, -12), (167, -25), (1180, -109), (1173, -110), (1041, -111), (914, -60), (509, -73), (1, 94), (165, -14), (90, -2), (479, 167), (536, 67), (627, 72), (122, -17), (147, -18), (4, -183), (688, 85), (561, 39), (1051, -126), (927, -106), (535, -188), (2, 200), (207, -43), (839, 192), (1048, -98), (1012, 119), (9, -172), (274, -59), (302, 0)])
]

private lemma chanSub1_final_valid : verifyRUPProof chanSub1DB4 chanSub1Batch5 = true := by
  decide

private def chanSub2AxHead : List Nat := [5400, 1872, 3816, 1664, 4560, 5208, 3840, 3416, 3848, 4720, 1369, 793, 865, 1513, 2809, 3457, 4105, 4753, 5401, 4177, 3025, 3097, 5689]

private def chanSub2AxBlocks : List (List Nat) :=
[
  [
    3169, 3817, 153, 5409, 369, 2529, 305, 1025,
    4913, 5561, 3689, 5633, 5705, 2537, 3833, 4481,
    5129, 3553, 2977, 1177, 3121, 1249, 3193, 4489,
    2337, 465, 5721, 609, 3065, 5657, 545, 3137
  ],
  [
    5729, 4505, 5153, 5737, 5161, 4521, 12530, 35858,
    41690, 47522, 36506, 42338, 48170, 37802, 49466, 44282,
    50762, 12674, 37946, 48458, 42698, 44642, 11890, 12106,
    12178, 48466, 35578, 6066, 6210, 35370, 47034, 36018
  ],
  [
    47682, 50922, 51570, 6282, 6354, 18666, 6426, 18738,
    44658, 41498, 47978, 31778, 43442, 49274, 38258, 50570,
    51218, 44666, 29698, 29770, 35602, 25314, 40938, 46770,
    51306, 41010, 37770, 50730, 51378, 6378, 23874, 48498
  ],
  [
    6450, 23946, 36906, 46778, 50090, 51386, 23594, 51602,
    18202, 48010, 38290, 50602, 38362, 50026, 38434, 50098,
    50746, 29434, 36706, 48370, 50962, 18858, 37002, 42834,
    44202, 37146, 38442, 35418, 41250, 36714, 42546, 43842
  ],
  [
    43491, 14979, 15627, 16275, 27939, 16923, 28587, 40251,
    8571, 35931, 41763, 33987, 34635, 40467, 36003, 41835,
    47667, 41907, 47739, 42555, 48387, 47811, 42051, 36947,
    42779, 48611, 16211, 33707, 16859, 28523, 44507, 42787
  ],
  [
    48619, 49915, 11035, 28531, 34363, 3331, 49987, 21475,
    22771, 29395, 43147, 50923, 51571, 43867, 49699, 44515,
    50347, 51643, 49123, 50419, 15003, 30771, 16515, 34659,
    48339, 50723, 50363, 9763, 15595, 27259, 10411, 16243
  ],
  [
    16891, 28555, 46051, 16315, 35827, 39715, 51379, 11203,
    11923, 11275, 41299, 47131, 47779, 48427, 43891, 47851,
    48499, 17395, 24675, 14955, 10419, 16251, 28563, 34395,
    16323, 46851, 30003, 49443, 3435, 29427, 26835, 30795
  ],
  [
    48291, 34683, 47067, 42531, 49659, 47211, 48507, 2499,
    50451, 34403, 16979, 9275, 50099, 34547, 34619, 30803,
    47723, 48371, 28931, 48443, 15395, 25259, 15539, 24691,
    30523, 42187, 13675, 14971, 44131, 33115, 16267, 33763
  ],
  [
    15043, 30019, 8635, 37795, 28075, 33907, 29443, 24907,
    44347, 33979, 30811, 16555, 42547, 41323, 42619, 2443,
    43267, 44563, 6403, 15475, 374620, 380452, 432940, 345460,
    173812, 174460, 464260, 168196, 174028, 58036, 168268, 168916
  ],
  [
    215644, 233140, 347556, 168996, 401996, 330140, 291404, 382636,
    57412, 57484, 267436, 384660, 437148, 279844, 77, 293,
    229, 517, 237, 453, 525, 597, 477, 213
  ]
]

private def chanSub2StepsChunk1 : List (List Int × List (Nat × Int)) :=
[
  ([189, 196, -191, -145], [(2, 200), (100, -43), (334, 39), (0, 51), (3, 7), (4, 112), (89, -26), (165, -24), (288, 114), (32, -173), (105, -167), (134, 0)]),
  ([-189, 190, -121, 32, -145, 40, -176, 27, 192], [(1, 94), (3, 7), (55, -72), (149, -16), (4, 112), (61, -22), (112, -187), (2, 200), (100, -43), (279, -117), (0, 51), (51, -2), (75, -24), (281, 105), (284, 119), (22, -137), (104, -131), (207, 82), (251, 118), (52, -4), (54, -59), (53, -57), (123, -9), (45, -29), (195, 133), (223, 138), (27, 0)]),
  ([190, -145, 192, 199, -121], [(4, 112), (60, -11), (117, -37), (3, 7), (112, -187), (205, 176), (0, 51), (92, -27), (61, -22), (2, 200), (100, -43), (279, -117), (111, 148), (145, -40), (59, -172), (317, -181), (326, -184), (56, -87), (177, -32), (101, -44), (302, 197), (328, 42), (377, -189), (162, -119), (343, 118), (53, -57), (123, -9), (54, -59), (1, 94), (82, -19), (55, -72), (149, -16), (252, -84), (264, -89), (348, 138), (27, 0)]),
  ([-147, -190, -176], [(4, 112), (61, -22), (3, 7), (21, -109), (103, -103), (0, 51), (51, -2), (143, 187), (18, -173), (105, -167), (210, 0)]),
  ([198, 192, 199], [(2, 200), (100, -43), (337, 42), (3, 7), (1, 94), (139, 91), (161, 176), (101, -44), (346, 194), (188, 145), (167, -27), (88, -20), (99, -35), (296, 156), (180, -34), (306, -149), (270, 121), (378, 190), (379, -147), (190, -196), (4, 112), (89, -26), (289, 191), (376, 189), (129, -18), (189, 119), (22, -137), (104, -131), (150, -17), (55, -72), (149, -16), (43, -37), (59, -172), (82, -19), (47, -40), (79, -39), (49, -41), (331, -178), (311, 169), (314, 174), (23, -146), (259, -85), (260, 118), (0, 51), (52, -4), (54, -59), (53, -57), (123, -9), (51, -2), (63, -29), (195, 133), (223, 138), (27, 0)]),
  ([-190, 39, 137, 33, -149, -42], [(1, 94), (3, 7), (55, -72), (149, -16), (143, 187), (187, 117), (0, 51), (104, -131), (132, -31), (139, 91), (161, 176), (379, -147), (303, 142), (30, -173), (105, -167), (160, -82), (51, -2), (207, -145), (95, -34), (193, 84), (255, 0)]),
  ([190, 192, 199], [(2, 200), (99, -35), (4, 112), (3, 7), (55, -72), (166, -25), (61, -22), (112, -187), (293, 151), (57, -108), (295, 154), (1, 94), (149, -16), (56, -87), (100, -43), (279, -117), (362, 145), (285, -120), (167, -27), (109, 115), (286, 121), (378, 0)]),
  ([-189, -190, 33, -149, -42, 27, 192], [(3, 7), (1, 94), (139, 91), (161, 176), (79, -39), (381, 137), (189, 119), (22, 0)]),
  ([192, 199], [(2, 200), (100, -43), (382, 190), (380, 198), (90, -33), (337, 42), (191, 149), (167, -27), (383, -189), (3, 7), (1, 94), (139, 91), (161, 176), (379, -147), (190, -196), (334, 39), (0, 51), (143, 187), (187, 117), (99, -35), (296, 156), (162, -119), (174, -31), (303, 142), (30, -173), (105, -167), (134, 0)]),
  ([-39, -176, 199, -190], [(0, 51), (3, 7), (384, 192), (186, 119), (22, -137), (104, -131), (369, -132), (2, 200), (79, -189), (176, -31), (136, -147), (1, 94), (139, 91), (102, 60), (135, 173), (20, -140), (158, -34), (185, 110), (28, -146), (299, -134), (340, 30), (155, -18), (261, 156), (372, -135), (341, 133), (53, -57), (123, -9), (54, -59), (370, -61), (344, 138), (27, -118), (172, 0)]),
  ([189, 147, -190, 199, 39], [(2, 200), (100, -43), (334, 196), (130, -18), (176, -31), (243, 183), (262, 34), (3, 7), (1, 94), (139, 91), (158, 140), (0, 51), (51, -2), (53, -57), (54, -59), (118, -8), (4, 112), (61, -22), (19, -109), (103, -103), (143, 187), (210, 167), (217, 173), (131, -24), (235, 119), (20, 0)]),
  ([-196, -121, -173, 147, -34, 199], [(1, 94), (3, 7), (55, -72), (149, -16), (4, 112), (179, 183), (17, -137), (104, -131), (157, -82), (0, 51), (51, -2), (139, 91), (158, 140), (19, -109), (103, -103), (206, -117), (92, -27), (193, 84), (20, -119), (252, 0)]),
  ([191, -34, 147, -173, -189, 199, 41], [(4, 112), (61, -22), (75, -24), (3, 7), (1, 94), (139, 91), (158, 140), (20, -119), (2, 200), (167, -27), (89, -26), (180, 192), (292, 121), (387, -196), (159, -183), (240, 18), (178, -153), (241, 31), (0, 51), (102, 60), (133, 137), (79, -39), (323, 178), (29, -117), (125, -105), (52, -4), (100, -43), (278, 187), (283, 114), (34, -181), (126, -169), (212, 0)]),
  ([181, -137, -192, 39, 183], [(93, -27), (1, 94), (3, 7), (55, -72), (149, -16), (267, 117), (139, 91), (147, -41), (97, -42), (257, 185), (330, 178), (29, 0)]),
  ([196, -191, 39, 33, 119, 147, 153, 199], [(1, 94), (3, 7), (55, -72), (149, -16), (2, 200), (167, -27), (139, 91), (101, -44), (325, -183), (365, 18), (99, -35), (307, 31), (0, 51), (102, 60), (133, 137), (165, -24), (291, -156), (296, 192), (389, 181), (34, -114), (154, -121), (253, 117), (88, -20), (48, -13), (294, 189), (238, 178), (29, 0)]),
  ([-34, -173, 41, -189, 39], [(1, 94), (3, 7), (55, -72), (149, -16), (4, 112), (18, -147), (96, -199), (388, 191), (139, 91), (94, -145), (146, -33), (158, 140), (20, -119), (178, -153), (390, 196), (179, 183), (17, -137), (104, -131), (157, -82), (0, 51), (51, -2), (19, -109), (103, -103), (206, -117), (2, 200), (167, -27), (193, 84), (252, 0)]),
  ([121, -191, 31, 196, 147, 27, -173], [(4, 112), (114, -16), (3, 7), (1, 94), (139, 91), (253, 117), (89, -26), (88, -20), (250, 185), (363, 142), (30, 0)]),
  ([142, 131, -176, 34, 199, 40, 39, 31, 147], [(0, 51), (51, -2), (2, 200), (99, -35), (300, -196), (307, 153), (308, 156), (1, 94), (359, 138), (27, -118), (172, -30), (3, 7), (110, 179), (101, -44), (309, -198), (324, -178), (327, 174), (356, 148), (53, -57), (360, 82), (4, 112), (23, -146), (219, 0)]),
  ([137, -173, 39, -176, 34, 199, 40, 147], [(2, 200), (167, -27), (3, 7), (104, -131), (0, 51), (132, -31), (393, 142), (30, -117), (1, 94), (55, -72), (149, -16), (99, -35), (300, -196), (307, 153), (308, 156), (266, 145), (67, -8), (53, -57), (347, 88), (142, -120), (374, -122), (354, 118), (52, -4), (54, -59), (123, -9), (51, -2), (170, -29), (195, 133), (223, 138), (27, 0)]),
  ([-173, -189, 199, 39, -176], [(75, -24), (91, -41), (391, -34), (85, -40), (4, 112), (18, -147), (394, 137), (22, -119), (17, -183), (240, 18), (384, 192), (389, 181), (34, -114), (154, -121), (1, 94), (88, -20), (48, -13), (89, -26), (238, 178), (249, 191), (50, -31), (2, 200), (101, -44), (310, -196), (167, -27), (392, 0)]),
  ([196, -189, -176, 40, -169, 39, 199], [(4, 112), (61, -22), (2, 200), (167, -27), (75, -24), (3, 7), (46, -37), (384, 192), (97, -42), (101, -44), (325, -183), (315, 181), (0, 51), (51, -2), (53, -57), (54, -59), (118, -8), (115, -29), (318, 194), (395, -173), (105, -167), (213, 131), (216, 137), (34, -114), (274, 105), (22, -119), (275, 117), (1, 94), (88, -20), (371, -107), (357, -93), (89, -26), (287, -121), (358, 185), (375, -204), (364, 178), (29, 0)]),
  ([-176, -190, 199], [(379, -147), (385, -39), (386, 189), (87, -40), (0, 51), (51, -2), (3, 7), (395, -173), (105, -167), (64, -37), (197, 169), (396, 196), (130, -18), (76, -31), (243, 183), (262, 34), (1, 94), (139, 91), (53, -57), (54, -59), (118, -8), (4, 112), (61, -22), (143, 187), (210, 103), (215, 109), (19, -140), (158, 0)]),
  ([-196, 147, -197, 32, -140, 199], [(1, 94), (3, 7), (55, -72), (149, -16), (130, -18), (76, -31), (243, 183), (262, 34), (4, 112), (17, -137), (104, -131), (157, -82), (0, 51), (51, -2), (19, -109), (103, -103), (206, -117), (2, 200), (167, -27), (139, 91), (253, 121), (53, -57), (54, -59), (118, -8), (58, -136), (183, -37), (190, -42), (144, 194), (316, 181), (208, 167), (217, 173), (387, 0)]),
  ([119, 196, 27, 40, -197, -140, -192, 183], [(3, 7), (46, -37), (59, -172), (186, -39), (144, 194), (313, 169), (314, 174), (25, -118), (269, 18), (0, 51), (66, -5), (44, -17), (268, 182), (127, -106), (164, -24), (102, 60), (231, 110), (26, 0)])
]

private def chanSub2StepsChunk2 : List (List Int × List (Nat × Int)) :=
[
  ([-119, -190, -181, -140, 179, -197, -194], [(74, -24), (3, 7), (143, 187), (20, -173), (105, -167), (163, -23), (0, 51), (52, -4), (54, -59), (53, -57), (123, -9), (51, -2), (65, -37), (197, 169), (224, 174), (25, -118), (151, -17), (4, 112), (23, -146), (222, -152), (2, 200), (99, -35), (118, -8), (60, -11), (110, -176), (198, -67), (202, 131), (216, 137), (34, -114), (200, 69), (70, -13), (201, 103), (215, 109), (33, -142), (237, -153), (280, -106), (282, 0)]),
  ([196, 40, -197, -140, 119, 199], [(0, 51), (3, 7), (4, 112), (2, 200), (167, -27), (384, 192), (399, 183), (17, -137), (104, -131), (132, -31), (101, -44), (73, -18), (236, 147), (301, 0)]),
  ([-190, 199], [(4, 112), (60, -11), (0, 51), (51, -2), (3, 7), (87, -40), (2, 200), (101, -44), (1, 94), (81, -14), (397, -176), (141, -179), (247, 184), (329, 197), (57, -108), (182, -37), (139, 91), (204, 181), (319, 194), (367, -66), (352, 140), (400, -119), (401, 196), (55, -72), (353, 143), (84, -32), (398, 147), (18, -173), (105, -167), (198, -67), (167, -27), (130, -18), (384, 192), (269, 183), (19, -109), (103, -103), (201, 0)]),
  ([-183, -117, 190], [(4, 112), (60, -11), (2, 200), (99, -35), (61, -22), (3, 7), (112, -187), (293, 151), (0, 51), (54, -59), (118, -8), (53, -57), (17, -137), (350, 109), (19, -140), (171, -29), (1, 94), (139, 91), (203, 145), (78, -39), (148, -41), (55, -72), (166, -25), (57, -108), (295, 154), (51, -2), (104, -131), (361, 103), (122, -38), (52, -4), (123, -9), (195, 133), (223, 138), (24, -182), (321, 170), (36, -177), (322, 178), (31, 0)]),
  ([140, 199], [(2, 200), (101, -44), (3, 7), (1, 94), (139, 91), (158, -34), (384, 192), (97, -42), (167, -27), (4, 112), (61, -22), (402, -190), (112, -187), (290, 117), (403, -183), (273, -147), (310, -196), (100, -43), (278, 191), (60, -11), (171, -29), (203, 145), (376, 189), (297, 194), (367, -66), (352, 176), (81, -14), (55, -72), (140, -143), (353, 179), (86, -40), (64, -37), (79, -39), (149, -16), (258, 181), (312, 169), (396, 0)]),
  ([40, -140, 27, 196, -192, 190], [(4, 112), (61, -22), (0, 51), (51, -2), (3, 7), (2, 200), (100, -43), (336, 197), (112, -187), (290, 117), (403, -183), (399, 119), (20, -173), (105, -167), (46, -37), (199, -103), (99, -35), (293, 151), (60, -11), (205, 176), (22, -137), (104, -131), (209, 0)]),
  ([199], [(3, 7), (404, 140), (2, 200), (167, -27), (101, -44), (384, 192), (97, -42), (4, 112), (61, -22), (402, -190), (112, -187), (290, 117), (403, -183), (339, -196), (405, 40), (41, 37), (65, -181), (0, 51), (51, -2), (53, -57), (54, -59), (118, -8), (62, -29), (116, -133), (195, 131), (216, 137), (52, -4), (42, -39), (389, 0)]),
  ([-183, 196, -140], [(4, 112), (2, 200), (99, -35), (61, -22), (3, 7), (19, -109), (103, -103), (0, 51), (51, -2), (17, -137), (104, -131), (209, -151), (293, 187), (54, -59), (118, -8), (53, -57), (351, 173), (73, -18), (132, -31), (236, 147), (18, 0)]),
  ([196, -140], [(406, 199), (98, -42), (407, -183), (332, 39), (0, 51), (3, 7), (4, 112), (96, -34), (156, -18), (272, 147), (18, -173), (105, -167), (134, 0)]),
  ([182, 17, 183, 39, 38], [(4, 112), (406, 199), (96, -34), (271, 146), (0, 51), (98, -42), (320, -170), (373, -171), (342, 169), (3, 7), (53, -57), (123, -9), (54, -59), (370, -61), (345, 174), (23, 0)]),
  ([-173, 183, -196], [(4, 112), (1, 94), (3, 7), (55, -72), (149, -16), (76, -31), (18, -147), (243, 18), (0, 51), (66, -5), (44, -17), (80, -39), (69, -38), (409, 182), (24, -138), (107, -133), (153, -145), (179, -34), (124, 82), (254, 146), (53, -57), (123, -9), (242, 174), (23, 0)]),
  ([138, 147, -196, -18], [(4, 112), (0, 51), (71, -85), (113, -16), (3, 7), (107, -133), (153, -145), (73, -183), (179, -34), (124, 82), (254, 146), (76, -31), (53, -57), (123, -9), (242, 174), (23, 0)]),
  ([147, 183, -196], [(4, 112), (179, -34), (76, -31), (243, 18), (0, 51), (66, -5), (44, -17), (300, 199), (411, 138), (24, -182), (271, 146), (128, -170), (80, -39), (3, 7), (102, 60), (232, 174), (23, 0)]),
  ([-174, 183, -140], [(4, 112), (61, -22), (3, 7), (408, 196), (412, 147), (72, -18), (406, 199), (98, -42), (0, 51), (66, -5), (51, -2), (410, -173), (105, -167), (23, -146), (184, -38), (220, 170), (230, 85), (263, 182), (26, -110), (106, -105), (52, -4), (24, -138), (107, -133), (211, -151), (2, 200), (99, -35), (194, 103), (119, -23), (25, -118), (1, 94), (55, -72), (149, -16), (138, 169), (225, 84), (256, 181), (366, -47), (349, 82), (68, -17), (222, -152), (276, 0)]),
  ([183, -140], [(4, 112), (408, 196), (412, 147), (72, -18), (406, 199), (98, -42), (0, 51), (66, -5), (52, -4), (3, 7), (413, -174), (108, -169), (80, -39), (228, -84), (229, 85), (263, 182), (53, -57), (123, -9), (54, -59), (233, -89), (234, 138), (24, 0)]),
  ([-140], [(0, 51), (3, 7), (414, 183), (19, -109), (103, -103), (131, -24), (2, 200), (99, -35), (4, 112), (61, -22), (51, -2), (17, -137), (104, -131), (209, -151), (293, 187), (54, -59), (118, -8), (53, -57), (351, 173), (20, -119), (73, -18), (194, 105), (277, 153), (18, -147), (239, 0)]),
  ([-196, 174, 137], [(4, 112), (60, -11), (415, -140), (3, 7), (108, -169), (169, -29), (1, 94), (139, 91), (203, 145), (0, 51), (51, -2), (53, -57), (54, -59), (118, -8), (104, -131), (196, -67), (201, 103), (215, 109), (52, -4), (80, -39), (200, 69), (227, 178), (31, 0)]),
  ([174, 137, 39], [(4, 112), (0, 51), (52, -4), (3, 7), (108, -169), (226, 170), (416, -196), (121, -30), (2, 200), (101, -44), (51, -2), (104, -131), (218, 134), (298, 195), (54, -59), (118, -8), (368, -58), (355, 173), (406, 199), (96, -34), (132, -31), (305, 147), (18, 0)]),
  ([173, 146, 37, 137], [(2, 200), (100, -43), (3, 7), (41, -40), (105, -167), (0, 51), (51, -2), (104, -131), (214, -194), (333, 187), (59, -172), (335, 190), (402, 199), (96, -34), (101, -44), (338, -195), (304, 30), (4, 112), (152, -17), (271, 182), (24, -138), (107, -133), (120, 0)]),
  ([-183], [(0, 51), (3, 7), (4, 112), (17, -137), (104, -131), (369, -132), (132, -31), (78, -39), (417, 174), (23, -146), (54, -59), (181, -37), (418, 173), (18, -147), (406, 199), (96, -34), (299, -134), (340, 30), (372, -135), (341, 133), (53, -57), (123, -9), (370, -61), (344, 138), (24, -182), (173, 0)]),
  ([-173], [(419, -183), (406, 199), (96, -34), (4, 112), (18, -147), (175, -31), (305, 196), (410, 0)]),
  ([137], [(420, -173), (4, 112), (406, 199), (98, -42), (419, -183), (0, 51), (3, 7), (105, -167), (134, -39), (332, 196), (416, 174), (23, -146), (54, -59), (181, -37), (418, 0)]),
  ([-174], [(0, 51), (51, -2), (3, 7), (420, -173), (105, -167), (54, -59), (181, -37), (4, 112), (60, -11), (421, 137), (137, 131), (415, -140), (192, 67), (198, 176), (419, -183), (406, 199), (98, -42), (77, -39), (332, 196), (412, 147), (21, -109), (103, -103), (61, -22), (53, -57), (168, -29), (1, 94), (139, 91), (203, 145), (23, -146), (184, -38), (221, 177), (38, -110), (106, -105), (194, 0)]),
  ([], [(4, 112), (1, 94), (82, -19), (0, 51), (3, 7), (53, -57), (123, -9), (54, -59), (52, -4), (422, -174), (108, -169), (420, -173), (105, -167), (134, -39), (419, -183), (228, -84), (233, -89), (248, -184), (406, 199), (98, -42), (118, -8), (102, 60), (244, 88), (265, 182), (81, -14), (415, -140), (140, -143), (421, 137), (83, -32), (245, 74), (246, 138), (24, 0)])
]

private def chanSub2Steps : List (List Int × List (Nat × Int)) :=
  chanSub2StepsChunk1 ++ chanSub2StepsChunk2

private def chanSub2Init : List (List Int) :=
  [[(basVar 0 1 2 : Int)], [(basVar 3 4 5 : Int)], [(basVar 6 7 8 : Int)],
   [(parVar 0 3 : Int)], [(basVar 0 4 6 : Int)]]

private def chanSub2DB : ClauseDB :=
  let pre := chanSub2Init ++ chanNegClauses
  [pre.take 32, pre.drop 32 ++ chanSub2AxHead.map decodeAxClause] ++
    chanSub2AxBlocks.map (List.map decodeAxClause)

private lemma chanSub2_rup_valid : verifyRUPProof chanSub2DB chanSub2Steps = true := by
  decide

private lemma chan_core {α : Type*} {M : Matroid α}
    (A B C : Fin 3 → α)
    (hA : IsBaseTriple M (A 0) (A 1) (A 2))
    (hB : IsBaseTriple M (B 0) (B 1) (B 2))
    (hC : IsBaseTriple M (C 0) (C 1) (C 2))
    (hextra : IsBaseTriple M (A 0) (B 0) (C 0) ∨ (Par M (A 0) (B 0) ∧ IsBaseTriple M (A 0) (B 1) (C 0))) :
    ∃ (σB σC : Equiv.Perm (Fin 3)),
      IsBaseTriple M (A 0) (B (σB 0)) (C (σC 0)) ∧
      IsBaseTriple M (A 1) (B (σB 1)) (C (σC 1)) ∧
      IsBaseTriple M (A 2) (B (σB 2)) (C (σC 2)) := by
  classical
  by_contra hnot
  let x : Fin 9 → α := ![A 0, A 1, A 2, B 0, B 1, B 2, C 0, C 1, C 2]
  have hxB : ∀ t : Fin 3, x (add3 t) = B t := by intro t; fin_cases t <;> rfl
  have hxC : ∀ t : Fin 3, x (add6 t) = C t := by intro t; fin_cases t <;> rfl
  have hIA := indep_singleton_of_isBaseTriple hA
  have hIB := indep_singleton_of_isBaseTriple hB
  have hIC := indep_singleton_of_isBaseTriple hC
  have hInd : ∀ i : Fin 9, M.Indep ({x i} : Set α) := by
    intro i; fin_cases i
    · exact hIA.1
    · exact hIA.2.1
    · exact hIA.2.2
    · exact hIB.1
    · exact hIB.2.1
    · exact hIB.2.2
    · exact hIC.1
    · exact hIC.2.1
    · exact hIC.2.2
  have hneg_all : ∀ cl ∈ chanNegClauses, evalClause (matroidEnv M x) cl = true := by
    intro cl hcl
    unfold chanNegClauses at hcl
    rw [List.mem_map] at hcl
    rcases hcl with ⟨⟨pB, pC⟩, hpair, rfl⟩
    unfold chanPairs at hpair
    rw [List.mem_flatMap] at hpair
    rcases hpair with ⟨pB', hpB, hmap⟩
    rw [List.mem_map] at hmap
    rcases hmap with ⟨pC', hpC, heq⟩
    cases heq
    obtain ⟨hB0, hB1, hB2⟩ := permOfTriple_apply pB hpB
    obtain ⟨hC0, hC1, hC2⟩ := permOfTriple_apply pC hpC
    simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      evalLit_neg_bas, hxB, hxC]
    by_cases h1 : IsBaseTriple M (x 0) (B pB.1) (C pC.1)
    · by_cases h2 : IsBaseTriple M (x 1) (B pB.2.1) (C pC.2.1)
      · refine Or.inr (Or.inr (fun h3 => hnot ⟨permOfTriple pB, permOfTriple pC, ?_⟩))
        rw [hB0, hB1, hB2, hC0, hC1, hC2]
        exact ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  rcases hextra with hsub1 | ⟨hpar03, hsub2⟩
  · have hpre : ∀ cl ∈ chanSub1Init ++ chanNegClauses, evalClause (matroidEnv M x) cl = true := by
      intro cl hcl
      rw [List.mem_append] at hcl
      rcases hcl with hinit | hneg
      · simp only [chanSub1Init, List.mem_cons, List.not_mem_nil, or_false] at hinit
        rcases hinit with rfl | rfl | rfl | rfl
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hA
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hB
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hC
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hsub1
      · exact hneg_all cl hneg
    have hdb0 : DBAllTrue (matroidEnv M x) chanSub1DB := by
      intro blk hblk cl hcl
      unfold chanSub1DB at hblk
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hblk
      rcases hblk with (rfl | rfl) | ⟨codes, _, rfl⟩
      · exact hpre cl (List.mem_of_mem_take hcl)
      · rw [List.mem_append] at hcl
        rcases hcl with hdrop | hax
        · exact hpre cl (List.mem_of_mem_drop hdrop)
        · exact decodeAxClause_sound hA hInd hax
      · exact decodeAxClause_sound hA hInd hcl
    have hdb_step_0 : DBAllTrue (matroidEnv M x) chanSub1DB1 := verifyRUPBatch_sound chanSub1Batch1 chanSub1DB hdb0 chanSub1_batch1_valid
    have hdb_step_1 : DBAllTrue (matroidEnv M x) chanSub1DB2 := verifyRUPBatch_sound chanSub1Batch2 chanSub1DB1 hdb_step_0 chanSub1_batch2_valid
    have hdb_step_2 : DBAllTrue (matroidEnv M x) chanSub1DB3 := verifyRUPBatch_sound chanSub1Batch3 chanSub1DB2 hdb_step_1 chanSub1_batch3_valid
    have hdb_step_3 : DBAllTrue (matroidEnv M x) chanSub1DB4 := verifyRUPBatch_sound chanSub1Batch4 chanSub1DB3 hdb_step_2 chanSub1_batch4_valid
    exact verifyRUPProof_sound chanSub1Batch5 chanSub1DB4 hdb_step_3 chanSub1_final_valid
  · have hpre : ∀ cl ∈ chanSub2Init ++ chanNegClauses, evalClause (matroidEnv M x) cl = true := by
      intro cl hcl
      rw [List.mem_append] at hcl
      rcases hcl with hinit | hneg
      · simp only [chanSub2Init, List.mem_cons, List.not_mem_nil, or_false] at hinit
        rcases hinit with rfl | rfl | rfl | rfl | rfl
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hA
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hB
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hC
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_par]; exact hpar03
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hsub2
      · exact hneg_all cl hneg
    apply verifyRUPProof_sound (env := matroidEnv M x) chanSub2Steps chanSub2DB _ chanSub2_rup_valid
    intro blk hblk cl hcl
    unfold chanSub2DB at hblk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hblk
    rcases hblk with (rfl | rfl) | ⟨codes, _, rfl⟩
    · exact hpre cl (List.mem_of_mem_take hcl)
    · rw [List.mem_append] at hcl
      rcases hcl with hdrop | hax
      · exact hpre cl (List.mem_of_mem_drop hdrop)
      · exact decodeAxClause_sound hA hInd hax
    · exact decodeAxClause_sound hA hInd hcl

/-- **Chan's Rank-3 Rota Basis Theorem** (Chan 1995):
Given any three `3`-element bases `A, B, C` of any matroid `M : Matroid α`, there exist permutations
`σB, σC ∈ S₃` such that `{A c, B (σB c), C (σC c)}` is a base of `M` for every `c ∈ Fin 3`. -/
theorem chan_rank3_triples {α : Type*} {M : Matroid α}
    (A B C : Fin 3 → α)
    (hA : IsBaseTriple M (A 0) (A 1) (A 2))
    (hB : IsBaseTriple M (B 0) (B 1) (B 2))
    (hC : IsBaseTriple M (C 0) (C 1) (C 2)) :
    ∃ (σB σC : Equiv.Perm (Fin 3)),
      IsBaseTriple M (A 0) (B (σB 0)) (C (σC 0)) ∧
      IsBaseTriple M (A 1) (B (σB 1)) (C (σC 1)) ∧
      IsBaseTriple M (A 2) (B (σB 2)) (C (σC 2)) := by
  classical
  have hIA := indep_singleton_of_isBaseTriple hA
  have hIB := indep_singleton_of_isBaseTriple hB
  have hfin3 : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
  have hC_swap : ∀ τ : Equiv.Perm (Fin 3), IsBaseTriple M (C (τ 0)) (C (τ 1)) (C (τ 2)) := by
    intro τ
    have hset : ({C (τ 0), C (τ 1), C (τ 2)} : Set α) = {C 0, C 1, C 2} := by
      ext t
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl)
        · rcases hfin3 (τ 0) with h | h | h <;> rw [h] <;> tauto
        · rcases hfin3 (τ 1) with h | h | h <;> rw [h] <;> tauto
        · rcases hfin3 (τ 2) with h | h | h <;> rw [h] <;> tauto
      · have hsurj := τ.surjective
        rintro (rfl | rfl | rfl)
        · obtain ⟨i, hi⟩ := hsurj 0; rw [← hi]; rcases hfin3 i with rfl | rfl | rfl <;> tauto
        · obtain ⟨i, hi⟩ := hsurj 1; rw [← hi]; rcases hfin3 i with rfl | rfl | rfl <;> tauto
        · obtain ⟨i, hi⟩ := hsurj 2; rw [← hi]; rcases hfin3 i with rfl | rfl | rfl <;> tauto
    have hinj : ∀ i j : Fin 3, i ≠ j → C (τ i) ≠ C (τ j) := by
      intro i j hij h_eq
      have hCinj : Function.Injective C := by
        intro u v huv
        fin_cases u <;> fin_cases v
        · rfl
        · exact (hC.1 huv).elim
        · exact (hC.2.1 huv).elim
        · exact (hC.1 huv.symm).elim
        · rfl
        · exact (hC.2.2.1 huv).elim
        · exact (hC.2.1 huv.symm).elim
        · exact (hC.2.2.1 huv.symm).elim
        · rfl
      exact hij (τ.injective (hCinj h_eq))
    exact ⟨hinj 0 1 (by decide), hinj 0 2 (by decide), hinj 1 2 (by decide), hset ▸ hC.2.2.2⟩
  by_cases hnp : NonPar M (A 0) (B 0)
  · rcases exists_isBaseTriple_of_nonPar hC hnp with h0 | h1 | h2
    · exact chan_core A B C hA hB hC (Or.inl (isBaseTriple_perm h0).2.2.1)
    · let τ := Equiv.swap (0 : Fin 3) 1
      obtain ⟨σB, σC, w0, w1, w2⟩ :=
        chan_core A B (C ∘ τ) hA hB (hC_swap τ) (Or.inl (isBaseTriple_perm h1).2.2.1)
      exact ⟨σB, σC.trans τ, w0, w1, w2⟩
    · let τ := Equiv.swap (0 : Fin 3) 2
      obtain ⟨σB, σC, w0, w1, w2⟩ :=
        chan_core A B (C ∘ τ) hA hB (hC_swap τ) (Or.inl (isBaseTriple_perm h2).2.2.1)
      exact ⟨σB, σC.trans τ, w0, w1, w2⟩
  · have hp03 : Par M (A 0) (B 0) := ⟨hIA.1, hIB.1, hnp⟩
    have hnp04 : NonPar M (A 0) (B 1) := by
      by_contra hnp'
      have hp04 : Par M (A 0) (B 1) := ⟨hIA.1, hIB.2.1, hnp'⟩
      have hp34 : Par M (B 0) (B 1) := par_trans hA (par_symm hp03) hp04
      exact par_not_isBaseTriple hp34 hB
    rcases exists_isBaseTriple_of_nonPar hC hnp04 with h0 | h1 | h2
    · exact chan_core A B C hA hB hC (Or.inr ⟨hp03, (isBaseTriple_perm h0).2.2.1⟩)
    · let τ := Equiv.swap (0 : Fin 3) 1
      obtain ⟨σB, σC, w0, w1, w2⟩ :=
        chan_core A B (C ∘ τ) hA hB (hC_swap τ) (Or.inr ⟨hp03, (isBaseTriple_perm h1).2.2.1⟩)
      exact ⟨σB, σC.trans τ, w0, w1, w2⟩
    · let τ := Equiv.swap (0 : Fin 3) 2
      obtain ⟨σB, σC, w0, w1, w2⟩ :=
        chan_core A B (C ∘ τ) hA hB (hC_swap τ) (Or.inr ⟨hp03, (isBaseTriple_perm h2).2.2.1⟩)
      exact ⟨σB, σC.trans τ, w0, w1, w2⟩

lemma isBaseTriple_iff_fin3 {α : Type*} {M : Matroid α} (f : Fin 3 → α) :
    (Function.Injective f ∧ M.IsBase (Set.range f)) ↔ IsBaseTriple M (f 0) (f 1) (f 2) := by
  have hrange : Set.range f = ({f 0, f 1, f 2} : Set α) := by
    ext t
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [hrange]
  constructor
  · rintro ⟨hinj, hB⟩
    exact ⟨fun h => absurd (hinj h) (by decide),
           fun h => absurd (hinj h) (by decide),
           fun h => absurd (hinj h) (by decide), hB⟩
  · rintro ⟨h01, h02, h12, hB⟩
    refine ⟨?_, hB⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h01 hij).elim
    · exact (h02 hij).elim
    · exact (h01 hij.symm).elim
    · rfl
    · exact (h12 hij).elim
    · exact (h02 hij.symm).elim
    · exact (h12 hij.symm).elim
    · rfl

/-- **Chan's Rank-3 Rota Basis Theorem** in `MatroidRotasBasisProp` form:
Every rank-3 matroid `M : Matroid α` satisfies Rota's Basis Conjecture at `n = 3`. -/
theorem chan_rank3_rotas_basis {α : Type*} (M : Matroid α) :
    MatroidRotasBasisProp M 3 := by
  intro B hB
  have h0 := (isBaseTriple_iff_fin3 (B 0)).mp (hB 0)
  have h1 := (isBaseTriple_iff_fin3 (B 1)).mp (hB 1)
  have h2 := (isBaseTriple_iff_fin3 (B 2)).mp (hB 2)
  obtain ⟨σ1, σ2, w0, w1, w2⟩ := chan_rank3_triples (B 0) (B 1) (B 2) h0 h1 h2
  refine ⟨![Equiv.refl (Fin 3), σ1, σ2], ?_⟩
  intro c
  rw [isBaseTriple_iff_fin3]
  fin_cases c
  · simpa using w0
  · simpa using w1
  · simpa using w2

/-! ## Section 5: The Rank-3 Two-by-Two Splice Theorem -/

private def spliceCandidates : List (Bool × Bool × (Fin 3 × Fin 3 × Fin 3)) :=
  [false, true].flatMap (fun sb =>
    [false, true].flatMap (fun sc =>
      permsFin3.map (fun pD => (sb, sc, pD))))

private def spliceNegClauses : List (List Int) :=
  spliceCandidates.map (fun (sb, sc, pD) =>
    let m1 : Fin 9 := if sb then 1 else 0
    let m2 : Fin 9 := if sb then 0 else 1
    let q0 : Fin 9 := if sc then 3 else 2
    let q1 : Fin 9 := if sc then 2 else 3
    [-(basVar (add6 pD.1) m1 4 : Int),
     -(basVar q0 (add6 pD.2.1) m2 : Int),
     -(basVar 5 q1 (add6 pD.2.2) : Int)])

private def spliceAxHead : List Nat := [4752, 5544, 1152]

private def spliceAxBlocks : List (List Nat) :=
[
  [
    1224, 3168, 3392, 4040, 5336, 4832, 3824, 2680,
    3976, 5272, 4912, 5560, 2392, 5496, 3840, 3992,
    3848, 4864, 5232, 4656, 5304, 5376, 4800, 5456,
    2737, 865, 2809, 3457, 1585, 1657, 1081, 1729
  ],
  [
    2377, 3025, 1153, 3097, 5689, 1225, 1873, 3169,
    3817, 4465, 5113, 153, 2097, 3393, 4041, 5337,
    3465, 297, 4185, 4833, 5481, 2313, 1737, 2385,
    3033, 3681, 4977, 5625, 513, 1809, 2457, 3105
  ],
  [
    4401, 5697, 1881, 2529, 3177, 4473, 305, 1025,
    2321, 4265, 4913, 5561, 1097, 2393, 4985, 521,
    2465, 3761, 4409, 5705, 593, 1241, 2537, 3833,
    4481, 5129, 1033, 1105, 3697, 1177, 1825, 3769
  ],
  [
    5713, 1249, 3841, 2337, 4281, 5649, 537, 1185,
    3777, 4425, 5721, 609, 1257, 2553, 4497, 5145,
    2417, 5009, 1841, 2489, 4433, 5729, 617, 1265,
    1913, 2561, 3209, 4505, 5153, 5737, 5161, 4521
  ],
  [
    47522, 36506, 49466, 50114, 36650, 42482, 48314, 49610,
    12746, 24410, 30890, 12818, 24482, 12890, 18722, 24554,
    42698, 31682, 29314, 35146, 40978, 46810, 31258, 38386,
    44218, 50050, 35290, 41122, 46954, 31402, 45010, 50842
  ],
  [
    23770, 31546, 12178, 23842, 30970, 31618, 23914, 31690,
    43354, 23418, 37026, 42858, 48690, 37674, 49338, 44802,
    50634, 51282, 47034, 43146, 51570, 23778, 31554, 23850,
    23922, 43362, 47978, 23786, 12770, 30914, 6362, 12194
  ],
  [
    47186, 24506, 30986, 50426, 12266, 44666, 11770, 36394,
    42226, 35242, 50938, 51586, 12130, 18610, 12202, 12850,
    47842, 48490, 50434, 12274, 41434, 18754, 31066, 43458,
    51234, 18330, 35826, 41658, 47490, 35970, 18618, 12210
  ],
  [
    23874, 18690, 24522, 12282, 18114, 23946, 12930, 18762,
    24594, 48002, 31154, 48650, 49298, 51242, 42242, 51314,
    41666, 47498, 44258, 50090, 51386, 41738, 47570, 42386,
    51458, 18482, 30146, 41810, 47642, 51530, 42530, 51602
  ],
  [
    48658, 11794, 48082, 31882, 49378, 50026, 50674, 35842,
    47506, 38434, 50098, 23602, 35914, 38506, 50170, 47002,
    47650, 48298, 50890, 36706, 50962, 36354, 42834, 37650,
    43482, 44130, 23466, 36426, 42258, 42906, 44850, 35850
  ],
  [
    41682, 38442, 44274, 38514, 44346, 18498, 35994, 31458,
    45066, 12090, 36714, 42546, 43194, 38010, 43842, 45138,
    36363, 42195, 27291, 27939, 18291, 24123, 25419, 37083,
    42915, 26715, 27363, 50691, 28011, 22827, 28659, 34491
  ],
  [
    27435, 28083, 28731, 46299, 41835, 7491, 42483, 48315,
    37947, 28875, 41907, 43851, 36795, 48459, 49755, 36867,
    42699, 38163, 43995, 25283, 36947, 42779, 37595, 49259,
    15563, 21395, 27227, 16211, 16859, 28523, 37091, 48755
  ],
  [
    20243, 31907, 37739, 49403, 21539, 27371, 50699, 28019,
    51347, 30683, 42347, 31979, 43643, 49475, 15779, 27443,
    33275, 44939, 16427, 28091, 33923, 39755, 51419, 17075,
    28739, 34571, 40403, 36587, 48251, 13907, 43067, 48899
  ],
  [
    15851, 21683, 45011, 50843, 16499, 51491, 17147, 22979,
    34643, 46307, 36659, 42491, 48323, 37955, 28883, 47099,
    42563, 48395, 43211, 49043, 43859, 49691, 23123, 28955,
    36803, 48467, 25787, 49115, 49763, 27083, 43355, 23995
  ],
  [
    47323, 36955, 42787, 26587, 38251, 49915, 9739, 33067,
    10387, 33715, 11035, 28531, 34363, 46027, 29251, 35083,
    40915, 44155, 3979, 21475, 33139, 50635, 22123, 33787,
    5275, 22771, 34435, 40267, 29395, 46891, 41707, 4123
  ],
  [
    33283, 33931, 34579, 35947, 4843, 41203, 47035, 45091,
    10747, 41923, 47755, 44515, 50347, 29683, 47179, 1171,
    36163, 47827, 50419, 24003, 14931, 9747, 33075, 10395,
    16227, 11043, 29259, 30555, 48051, 15651, 33147, 50643
  ],
  [
    33795, 5283, 28611, 34443, 46107, 41643, 38403, 44235,
    50067, 33219, 33867, 5355, 38547, 33363, 40491, 41211,
    4275, 50931, 39915, 5571, 46395, 41931, 36171, 47835,
    50427, 42075, 38835, 12347, 29843, 35675, 47339, 14939
  ],
  [
    9755, 15587, 44747, 50579, 10403, 16235, 33731, 11051,
    16883, 34379, 46043, 46763, 50651, 51299, 16955, 46115,
    35819, 41651, 50075, 34523, 46907, 35387, 41219, 36683,
    5579, 11411, 46403, 41291, 47123, 41939, 47771, 50363
  ],
  [
    47195, 47843, 29771, 35603, 41435, 42083, 35683, 42811,
    15595, 21427, 16891, 22723, 28555, 18907, 36403, 42235,
    48067, 14371, 37699, 43531, 21499, 22147, 51307, 22795,
    40291, 24163, 37123, 42955, 48787, 21571, 22219, 39715
  ],
  [
    51379, 22867, 46195, 36547, 48211, 15811, 44971, 50803,
    16459, 28123, 51451, 17107, 40435, 46267, 35971, 41803,
    37267, 15883, 16531, 22363, 41299, 47779, 7603, 42595,
    48427, 43243, 49075, 51667, 47203, 47851, 7675, 48499
  ],
  [
    2491, 37483, 49147, 17395, 37555, 10987, 12363, 24027,
    47355, 7179, 25323, 43467, 10419, 16251, 33747, 11067,
    18915, 30579, 49371, 22155, 27987, 33819, 22803, 34467,
    17691, 843, 24171, 41667, 47499, 43611, 20931, 4731
  ],
  [
    28059, 28707, 46923, 30723, 12003, 4875, 5523, 34683,
    7539, 48363, 43179, 47211, 47859, 8331, 8979, 49803,
    50451, 12939, 7755, 9699, 21363, 48659, 11075, 22739,
    18923, 30587, 36419, 48083, 20219, 33179, 23531, 29363
  ],
  [
    24179, 47507, 38435, 50099, 5387, 22883, 35267, 30731,
    33323, 28787, 34619, 47651, 1643, 5531, 17195, 23027,
    34691, 23747, 47075, 18563, 7547, 8195, 49019, 4307,
    27635, 5603, 11435, 17267, 23099, 28931, 47147, 1139
  ],
  [
    47795, 49091, 49739, 50387, 7763, 9707, 12379, 24043,
    7195, 38299, 15619, 27931, 33763, 35131, 40963, 30595,
    2083, 2731, 37723, 21523, 27355, 33187, 16339, 33835,
    29371, 35203, 41035, 18355, 24187, 35851, 41683, 37147
  ],
  [
    20947, 26779, 38443, 44275, 9931, 27427, 28075, 33907,
    11947, 35275, 30739, 4819, 33979, 35995, 16555, 35419,
    36067, 7555, 36715, 42547, 41323, 24475, 41971, 19291,
    42619, 8275, 3091, 43915, 27067, 44563, 23899, 3163
  ],
  [
    15475, 21307, 327964, 329260, 447844, 110236, 215212, 168556,
    331852, 55228, 323500, 375988, 428476, 329332, 434308, 393484,
    445972, 399316, 405148, 457636, 463468, 401908, 463540, 464260,
    109876, 110524, 285484, 162436, 214924, 168268, 110596, 215572
  ],
  [
    110668, 215644, 323508, 375996, 428484, 329988, 434964, 272316,
    384420, 435036, 394212, 384492, 401988, 429276, 109236, 173388,
    225876, 115716, 437124, 214932, 115788, 168276, 220764, 226596,
    331572, 110604, 215580, 116436, 168924, 273900, 227244, 332220
  ],
  [
    215652, 168996, 221484, 284060, 453836, 110396, 372836, 168716,
    285356, 464276, 324956, 378092, 431228, 402068, 284204, 284852,
    285500, 325748, 378236, 279092, 284924, 401564, 110612, 116444,
    273908, 431372, 384716, 110684, 273980, 402284, 464284, 168796
  ],
  [
    214948, 284932, 215596, 169012, 279820, 214236, 225900, 214956,
    284940, 215604, 215676, 109988, 214964, 115820, 284948, 215612,
    273932, 174788, 110716, 215692, 116548, 169036, 221524, 279844,
    77, 149, 221, 293, 157, 229, 301, 373
  ],
  [
    445, 517, 589, 21, 93, 381, 453, 525,
    597, 101, 389, 37, 181, 541, 613, 117,
    261, 125, 197, 133, 421, 141, 213
  ]
]

private def spliceInit : List (List Int) :=
  [[-(parVar 0 1 : Int)], [-(parVar 2 3 : Int)],
   [(basVar 2 0 4 : Int)], [(basVar 5 3 1 : Int)], [(basVar 6 7 8 : Int)]]

private def spliceDB : ClauseDB :=
  [spliceInit ++ spliceNegClauses ++ spliceAxHead.map decodeAxClause] ++
    spliceAxBlocks.map (List.map decodeAxClause)

private def spliceBatch1 : List (List Int × List (Nat × Int)) :=
[
  ([197, -169, 33, 198, 184, 40, 199], [(3, 88), (4, 200), (159, -44), (719, -143), (720, -149), (842, 141), (157, -35), (738, 155), (122, -19), (894, -94), (532, -148), (904, 120), (20, 0)]),
  ([191, 198, 199, 192], [(4, 200), (285, -26), (158, -43), (795, 41), (2, 69), (243, 169), (797, 42), (306, -33), (153, -184), (3, 88), (122, -19), (46, -40), (951, 197), (332, 148), (18, -113), (48, 20), (131, -94), (189, -12), (157, -35), (687, 155), (573, 141), (85, -17), (253, -118), (287, -27), (596, 120), (20, 0)]),
  ([-141, -120, 198, 41], [(2, 69), (135, -33), (4, 200), (159, -44), (56, -4), (921, -50), (83, -12), (559, 177), (22, -133), (20, -169), (832, -194), (717, -140), (931, -53), (891, -196), (718, -142), (941, -144), (815, 0)]),
  ([-177, 141, 198, -120], [(84, -12), (2, 69), (22, -133), (238, -33), (557, 0)]),
  ([196, 169, -188, 140, -133, -148, 198], [(2, 69), (56, -4), (461, 39), (176, -37), (350, 176), (9, -106), (319, 0)]),
  ([-196, -33, -120, -148, 26, -191, 23, -173, 195, 34, 199], [(209, -5), (49, -20), (242, -185), (142, -41), (2, 69), (60, -11), (575, 121), (121, -39), (99, -38), (305, 178), (240, -177), (764, 170), (6, -112), (565, 91), (568, 176), (10, -134), (239, -70), (545, 114), (9, -106), (231, -12), (212, -18), (3, 88), (85, -17), (102, -13), (562, 93), (569, -92), (601, 85), (385, 0)]),
  ([-33, -148, 199, -188, 34, -120, -173], [(3, 88), (85, -17), (49, -20), (242, -185), (4, 200), (137, -155), (328, -41), (135, -141), (138, -198), (954, -177), (569, -92), (2, 69), (102, -13), (285, -26), (306, 191), (91, -23), (304, -195), (956, -196), (241, -178), (563, -93), (593, -85), (575, 121), (567, 114), (134, -140), (238, 133), (955, 169), (18, -113), (205, -5), (622, 118), (60, -11), (552, 176), (9, -106), (426, 0)]),
  ([196, -118, -173, -148, 33, 198, 41], [(2, 69), (60, -11), (4, 200), (159, -44), (718, -142), (549, 140), (14, -119), (183, -5), (782, -178), (552, 176), (9, -106), (276, -24), (3, 88), (85, -17), (426, 85), (468, 0)]),
  ([-120, 198, 38, 34, 199, -173, -121, 182, -191, 185], [(132, -20), (2, 69), (60, -11), (3, 88), (85, -17), (142, -41), (953, -141), (954, -177), (430, -92), (622, 118), (570, -149), (595, -146), (597, 148), (781, 188), (957, -33), (958, 196), (121, -39), (4, 200), (159, -44), (741, -195), (766, 170), (8, -140), (550, -91), (6, -112), (565, 0)]),
  ([-147, -148, 181, 120, 184, -188, 26, -191, -173], [(2, 69), (56, -4), (12, -112), (213, -24), (60, -11), (572, 176), (9, -106), (91, -23), (545, 114), (666, 113), (18, -169), (311, -37), (3, 88), (80, -8), (15, -109), (398, -60), (1, -9), (508, 174), (218, -7), (510, 25), (219, -72), (342, 59), (24, -172), (349, 0)]),
  ([198, 192, 199], [(4, 200), (157, -35), (287, -27), (688, 156), (952, 191), (234, -20), (308, -34), (159, -44), (733, -149), (3, 88), (122, -19), (158, -43), (797, 42), (333, 121), (85, -17), (38, -38), (263, 173), (151, -182), (154, -185), (959, -120), (624, 94), (627, 148), (150, -181), (153, -184), (193, -23), (596, 118), (663, 188), (285, -26), (960, -147), (274, -24), (2, 69), (142, -41), (331, -196), (782, -178), (942, -180), (816, 176), (9, -106), (102, -13), (940, -78), (626, -93), (902, 114), (666, 113), (56, -4), (319, -39), (459, 169), (18, 0)]),
  ([196, -188, -148, 39, 113, 23, -198, -173, 18, -156, 199], [(1, -9), (2, 69), (4, 200), (147, -34), (159, -44), (731, -147), (775, -183), (919, 119), (14, -140), (215, -31), (127, -32), (714, 197), (900, 89), (481, 138), (138, -33), (60, -11), (576, 176), (16, -137), (203, -5), (9, -106), (389, -70), (276, -24), (56, -4), (447, 51), (454, 105), (665, 103), (433, 170), (6, -112), (186, -12), (21, -177), (387, 0)]),
  ([26, 120, -148, 184, 181, -188, -147, -173, 113], [(91, -23), (658, 191), (960, 0)]),
  ([120, -148, 113, 199, 39, 18, 192], [(3, 88), (122, -19), (4, 200), (287, -27), (615, -184), (621, 42), (150, -181), (193, -23), (158, -43), (85, -17), (596, 118), (663, 188), (961, 198), (692, -190), (229, -40), (793, 173), (614, 156), (962, 196), (331, 147), (963, 26), (284, 177), (2, 69), (236, 105), (21, 0)]),
  ([176, 177, 38, -120, -198], [(138, -33), (2, 69), (60, -11), (576, 140), (216, -39), (143, -41), (552, 178), (764, 170), (8, 0)]),
  ([-26, -120, 38, -148, 141], [(2, 69), (60, -11), (4, 200), (133, -191), (306, -33), (285, 198), (236, 105), (21, -177), (577, 12), (965, 176), (10, -134), (232, -142), (549, 140), (292, -30), (102, -13), (39, -5), (715, 195), (441, 170), (8, 0)]),
  ([-140, -148, 27, -169, 192, -42, -120], [(156, -199), (961, 198), (143, -41), (3, 88), (153, -184), (199, -38), (2, 69), (60, -11), (263, 173), (14, -119), (150, -181), (210, -18), (4, 200), (335, 156), (631, 147), (12, -112), (20, -141), (966, -26), (152, -183), (166, -16), (70, -37), (329, 84), (584, 117), (360, 91), (361, 176), (547, 191), (158, -43), (85, -17), (8, -170), (262, -85), (590, -118), (691, -188), (781, 177), (56, -4), (170, -22), (346, 105), (21, 0)]),
  ([-148, -169, 192, 199], [(18, -113), (116, -39), (4, 200), (158, -43), (797, 42), (43, -18), (964, 120), (3, 88), (85, -17), (38, -38), (20, -141), (966, -26), (2, 69), (60, -11), (287, -27), (967, -140), (961, 198), (138, -33), (548, -67), (549, 142), (235, -20), (154, -185), (143, -41), (334, 149), (566, 91), (568, 176), (10, -134), (232, -12), (541, -112), (0, -2), (920, -47), (809, 51), (9, -106), (168, -22), (545, 114), (571, -155), (651, -151), (157, -35), (215, -31), (75, -5), (496, -153), (653, -105), (676, 0)]),
  ([140, -120, 30, 141, -198], [(138, -33), (2, 69), (60, -11), (576, 176), (215, -31), (549, 142), (704, 134), (10, 0)]),
  ([-169, 192, 199], [(3, 88), (80, -8), (1, -9), (2, 69), (4, 200), (158, -43), (797, 42), (263, 173), (85, -17), (287, -27), (122, -19), (157, -35), (688, 156), (968, -148), (633, 120), (197, -30), (20, -141), (961, 198), (969, 140), (8, -170), (262, -85), (116, -39), (43, -18), (308, -34), (597, 146), (591, 147), (12, -112), (213, -24), (589, 89), (14, -119), (480, 110), (70, -37), (30, -16), (150, -181), (60, -11), (329, 84), (584, 117), (360, 91), (361, 176), (15, -109), (202, -5), (927, -83), (590, -118), (839, -106), (487, 153), (10, -134), (270, -23), (388, -60), (393, 0)]),
  ([148, 134, 169, 84, 38, -120, 31, 85, 34], [(3, 88), (197, -30), (85, -17), (597, 146), (697, 147), (106, -18), (2, 69), (56, -4), (451, 93), (601, 92), (930, -168), (486, -183), (592, -182), (845, 177), (485, 133), (22, 0)]),
  ([-176, 119, 169, 183, 84, -120, 38, 170, 31, 85, 34, 185], [(0, -2), (167, -16), (2, 69), (56, -4), (359, -181), (345, 91), (588, 42), (4, 200), (335, 156), (10, -134), (971, 148), (9, -106), (909, 5), (181, -167), (201, 67), (381, 177), (144, -27), (178, -82), (3, 88), (85, -17), (183, -118), (582, -117), (628, 145), (921, -50), (824, 133), (22, 0)]),
  ([-140, -120, -198, 169, 34, -42, -156], [(156, -199), (235, -20), (144, -27), (2, 69), (60, -11), (3, 88), (263, 173), (14, -119), (152, -183), (259, -84), (153, -184), (199, -38), (8, -170), (297, -31), (262, -85), (154, -185), (972, -176), (261, -91), (543, 93), (625, 121), (939, -76), (901, 112), (4, 200), (158, -43), (330, -189), (216, -39), (792, 196), (948, -163), (893, 147), (12, 0)]),
  ([-177, 16, 84, 34, -173, 31, 134, 169, -120], [(4, 200), (158, -43), (99, -38), (159, -44), (22, -133), (2, 69), (56, -4), (494, -196), (740, -195), (790, 188), (456, -51), (857, 105), (493, -147), (724, -146), (358, -145), (359, -181), (636, -199), (844, 148), (21, 0)]),
  ([-120, 169, 20, -149, -198, -42, 34, -156], [(2, 69), (56, -4), (259, -84), (973, -140), (247, -16), (3, 88), (263, 173), (215, -31), (312, -37), (350, 176), (10, -134), (974, -177), (264, -92), (291, -30), (85, -17), (623, 146), (697, 147), (106, -18), (80, -8), (15, -109), (60, -11), (136, -33), (549, 142), (232, -12), (345, 91), (540, 67), (12, -112), (192, -23), (395, 73), (399, 113), (24, -172), (260, -87), (266, -22), (346, 105), (4, 200), (157, -35), (237, -26), (571, -155), (660, 152), (925, -58), (853, 137), (16, -119), (452, 0)]),
  ([-176, 5, 169, 181, -148, -173, 120, 184, 33, -188, 24, -118, 38, 177], [(3, 88), (80, -8), (9, -106), (85, -17), (426, 85), (468, 119), (16, -137), (284, -26), (139, -41), (754, 191), (960, -147), (196, -30), (89, -23), (2, 69), (56, -4), (71, -37), (351, -84), (462, 51), (466, 105), (665, 103), (433, 170), (6, -112), (186, -12), (250, -18), (486, -183), (122, -19), (602, 89), (609, 42), (264, -92), (395, 73), (129, -40), (319, -39), (469, 189), (538, -190), (767, 174), (776, 172), (26, -141), (403, 0)]),
  ([177, 31, 169, 120, 33, -188, -118, 34, -148, -42, -156, 20, -149, 41], [(264, -92), (3, 88), (85, -17), (623, 146), (150, -181), (153, -184), (282, -26), (4, 200), (158, -43), (594, 121), (155, -192), (679, 191), (263, 173), (960, -147), (184, -5), (274, -24), (101, -38), (976, -176), (261, -91), (2, 69), (60, -11), (565, 112), (216, -39), (56, -4), (291, -30), (697, 134), (331, -196), (461, -133), (464, 51), (472, 170), (6, 0)]),
  ([105, -42, -148, -156, 120, 192, 169], [(2, 69), (60, -11), (243, -41), (56, -4), (259, -84), (907, 133), (150, -181), (153, -184), (3, 88), (193, -23), (4, 200), (158, -43), (85, -17), (145, -27), (596, 118), (663, 188), (236, -26), (921, -50), (830, -187), (931, -53), (886, -189), (819, 191), (263, 173), (960, -147), (165, -16), (345, 91), (154, -185), (553, 176), (274, -24), (846, 51), (454, 106), (9, 0)]),
  ([192, 199], [(4, 200), (158, -43), (797, 42), (287, -27), (970, -169), (961, 198), (235, -20), (334, 149), (308, -34), (157, -35), (688, 156), (975, -120), (3, 88), (122, -19), (633, 148), (978, 105), (21, -177), (138, -33), (193, -23), (85, -17), (596, 118), (663, 188), (143, -41), (977, 31), (2, 69), (215, 140), (263, 173), (297, 119), (14, 0)]),
  ([-31, -173, 120, -184, 27], [(3, 88), (85, -17), (596, 118), (2, 69), (215, 140), (14, -119), (183, -5), (7, -106), (4, 200), (115, -196), (276, -24), (426, 85), (468, 0)]),
  ([-24, -156, -173], [(2, 69), (213, 112), (274, 147), (12, 0)]),
  ([-140, 24, 27, 120, -184, -173], [(3, 88), (193, -23), (7, -106), (85, -17), (596, 118), (14, -119), (657, 0)])
]

private lemma splice_batch1_valid : verifyRUPBatch spliceDB spliceBatch1 = true := by
  decide

private def spliceDB1 : ClauseDB := pushBatch spliceDB spliceBatch1

private def spliceBatch2 : List (List Int × List (Nat × Int)) :=
[
  ([119, -148, 38, 140, 169, 27, -192, 24, 120], [(2, 69), (56, -4), (3, 88), (193, -23), (85, -17), (596, 118), (657, 106), (9, -176), (350, 37), (4, 200), (158, -43), (243, -41), (60, -11), (580, -198), (795, 191), (939, -76), (905, 112), (6, -170), (173, -51), (0, -2), (1, -9), (670, -110), (122, -19), (613, -89), (913, 174), (477, 59), (479, 105), (21, -177), (175, -67), (341, 0)]),
  ([176, 34, -173, 199, 140, 169], [(4, 200), (157, -35), (739, 156), (2, 69), (60, -11), (159, -44), (243, -41), (580, -198), (799, -194), (823, -91), (908, 112), (56, -4), (216, -39), (459, 178), (733, -149), (877, 147), (12, 0)]),
  ([-112, 137, 32, 31, -148, 106, -173, -184], [(4, 200), (5, -134), (6, -170), (916, 5), (12, -147), (711, 138), (203, 0)]),
  ([177, 189, 24, 106, -184, 30, 12, -195, 38, -176], [(444, 141), (71, -37), (743, 167), (808, 105), (19, 0)]),
  ([170, -148, 169, 38, 23, -184, 24, 30, 12, -195, -176, 5], [(9, -106), (490, -189), (986, 177), (412, 70), (416, 113), (2, 69), (56, -4), (21, -105), (454, -51), (441, 134), (464, 133), (17, 0)]),
  ([-148, -173, 199, 169, 120], [(3, 88), (122, -19), (979, 192), (155, -42), (621, 184), (4, 200), (287, -27), (980, -31), (2, 69), (56, -4), (99, -38), (193, -23), (614, 156), (981, -24), (157, -35), (60, -11), (923, -66), (147, -34), (982, -140), (984, 176), (983, 119), (16, -137), (127, -32), (9, -106), (985, -112), (828, -151), (939, -76), (903, -155), (818, 153), (945, -124), (881, 152), (96, -30), (190, -12), (80, -8), (406, 195), (404, 146), (434, 109), (15, -147), (184, -5), (987, 170), (117, -39), (707, -196), (461, -133), (102, -13), (484, 142), (702, 29), (851, 67), (85, -17), (596, 118), (426, 85), (105, -18), (608, -183), (460, -84), (462, 51), (466, 105), (19, -141), (172, 0)]),
  ([176, 91, -137, 41, 42, 140], [(4, 200), (158, -43), (2, 69), (60, -11), (580, -198), (795, 191), (578, -185), (796, 192), (911, 112), (216, -39), (552, 178), (769, 183), (11, 0)]),
  ([24, -137, 169, -192, 27, -34, 120, -173], [(3, 88), (122, -19), (634, 184), (982, -140), (256, -91), (2, 69), (243, -41), (155, -42), (989, 176), (16, -119), (321, -39), (71, -37), (980, -31), (42, -18), (605, -89), (612, 183), (760, 181), (56, -4), (921, -50), (825, 84), (61, -16), (60, -11), (94, -30), (193, -23), (4, 200), (157, -35), (85, -17), (596, 118), (148, -156), (661, 152), (307, -153), (698, 134), (5, -112), (360, -117), (584, 0)]),
  ([-173, 169, 120, 199], [(4, 200), (287, -27), (3, 88), (122, -19), (988, -148), (633, -156), (979, 192), (635, 34), (257, 137), (990, 24), (2, 69), (213, 112), (193, -23), (157, -35), (85, -17), (596, 118), (661, 152), (272, 134), (634, 184), (5, 0)]),
  ([-176, 134, 183, -192, 27, 120, -137], [(16, -119), (632, 18), (3, 88), (85, -17), (34, -5), (2, 69), (193, -23), (275, -24), (596, 118), (657, 106), (122, -19), (634, 184), (7, -140), (215, -31), (1, -9), (613, -89), (670, -110), (847, 60), (9, -148), (211, -138), (470, 0)]),
  ([-112, 169, 199, 120], [(0, -2), (2, 69), (56, -4), (3, 88), (80, -8), (991, -173), (979, 192), (323, -40), (515, 184), (5, -134), (4, 200), (159, -44), (780, 197), (937, -63), (899, 137), (11, -183), (287, -27), (992, -176), (350, 37), (69, -167), (32, -38), (216, -39), (778, 174), (931, -53), (869, 59), (174, -57), (340, 51), (380, 170), (193, -23), (155, -42), (800, -196), (459, 178), (774, 198), (60, -11), (939, -76), (906, 140), (7, -106), (871, 60), (76, -5), (432, -152), (157, -35), (388, 109), (659, 154), (122, -19), (938, -90), (897, 148), (6, 0)]),
  ([176, 112, -118, -184, -197, 23, 169], [(2, 69), (56, -4), (350, 37), (0, -2), (32, -38), (243, -41), (4, 200), (158, -43), (50, -22), (60, -11), (579, -191), (794, -187), (216, -39), (459, 178), (773, 189), (309, 105), (915, 140), (7, -106), (646, 103), (655, 188), (754, 177), (310, 136), (213, -24), (657, 119), (28, 0)]),
  ([169, 120, 199], [(979, 192), (993, -112), (3, 88), (85, -17), (4, 200), (287, -27), (596, 118), (80, -8), (991, -173), (323, -40), (515, 184), (159, -44), (780, 197), (193, -23), (994, 176), (937, -63), (899, 137), (16, -119), (321, -39), (71, -37), (2, 69), (213, -24), (681, 189), (761, 187), (56, -4), (921, -50), (830, 105), (63, -22), (60, -11), (657, 106), (7, -140), (363, -151), (157, -35), (164, -16), (670, -110), (161, -7), (122, -19), (1, -9), (449, 59), (613, -89), (500, 87), (585, 117), (9, -148), (633, -156), (654, 0)]),
  ([148, -153, -176, -184, 199], [(3, 88), (122, -19), (618, 34), (80, -8), (227, -32), (512, 137), (16, -119), (307, 0)]),
  ([140, 112, 23, -169, -176, 199, -184], [(2, 69), (213, -24), (4, 200), (157, -35), (60, -11), (923, -66), (828, -151), (939, -76), (903, -155), (818, 153), (996, 148), (9, -106), (18, -113), (666, -114), (669, 26), (667, 152), (934, -107), (813, 105), (19, -141), (283, 0)]),
  ([112, -176, 120, 199], [(979, 192), (323, -40), (4, 200), (159, -44), (287, -27), (3, 88), (122, -19), (634, 184), (780, 197), (128, -32), (193, -23), (995, 169), (997, 140), (7, -106), (2, 69), (213, -24), (85, -17), (596, 118), (657, 119), (16, -137), (80, -8), (982, -173), (535, 0)]),
  ([24, -140, -197, 27, 120, -184, -176], [(128, -32), (3, 88), (193, -23), (7, -106), (85, -17), (596, 118), (657, 119), (16, -137), (80, -8), (982, -173), (535, 0)]),
  ([-137, -176, -192, 27, 120, -112], [(11, -183), (992, 134), (3, 88), (122, -19), (634, 184), (5, 0)]),
  ([-176, 120, 199], [(3, 88), (979, 192), (4, 200), (287, -27), (998, 112), (1000, -137), (257, -34), (159, -44), (122, -19), (635, 156), (641, 148), (732, 197), (80, -8), (937, -63), (899, 173), (634, 184), (980, -31), (12, -147), (707, -196), (155, -42), (85, -17), (596, 118), (9, -106), (250, -18), (5, -134), (488, -85), (591, -146), (598, -182), (99, -38), (784, 188), (995, 169), (116, -39), (18, -113), (193, -23), (2, 69), (102, -13), (928, -104), (834, -70), (981, -24), (666, -114), (848, 93), (873, 198), (962, 0)]),
  ([137, 120, 199], [(979, 192), (155, -42), (995, 169), (70, -37), (1001, -176), (2, 69), (60, -11), (4, 200), (157, -35), (3, 88), (257, -34), (739, 156), (301, -32), (159, -44), (80, -8), (512, 148), (714, 197), (937, -63), (899, 173), (981, -24), (287, -27), (122, -19), (621, 184), (982, -140), (370, -194), (748, -181), (783, 187), (923, -66), (831, 112), (729, -145), (821, 147), (12, 0)]),
  ([140, -169, 199, -137, 176], [(4, 200), (2, 69), (60, -11), (915, 112), (11, -183), (166, -16), (70, -37), (370, -194), (159, -44), (748, -181), (798, -198), (961, 192), (155, -42), (56, -4), (823, -91), (345, 84), (586, 0)]),
  ([-112, 120, 199], [(3, 88), (80, -8), (993, 169), (1002, 137), (1001, -176), (1003, 140), (979, 192), (11, -183), (275, -24), (4, 200), (287, -27), (122, -19), (634, 184), (982, -173), (155, -42), (116, -39), (786, 189), (7, -106), (315, -38), (323, -40), (778, 174), (204, -5), (5, -134), (394, 60), (407, 170), (193, -23), (432, -152), (157, -35), (398, 109), (659, 154), (938, -90), (897, 148), (6, 0)]),
  ([-34, -184, 23, 12, 141, -84, -118], [(3, 88), (85, -17), (258, -92), (429, 113), (255, 133), (17, 0)]),
  ([120, 199], [(2, 69), (56, -4), (3, 88), (80, -8), (995, 169), (1002, 137), (1001, -176), (1003, 140), (1004, -112), (213, -24), (4, 200), (287, -27), (122, -19), (979, 192), (634, 184), (982, -173), (70, -37), (60, -11), (369, -187), (158, -43), (746, 189), (7, -106), (315, -38), (193, -23), (668, 188), (749, 167), (923, -66), (806, 67), (81, -12), (323, -40), (752, 172), (85, -17), (596, 118), (657, 119), (26, -141), (396, 73), (408, 177), (250, -18), (925, -58), (860, 109), (13, -183), (155, -42), (610, -147), (453, 84), (1005, -34), (944, -99), (878, 89), (606, 148), (21, -105), (125, -32), (28, -136), (67, -29), (123, -25), (607, 156), (682, 154), (710, 151), (807, 57), (57, -7), (922, -56), (827, 108), (64, -22), (346, 0)]),
  ([173, 39, 170, -140, 38, -188, -89], [(91, -23), (3, 88), (80, -8), (435, 109), (409, 182), (751, 183), (13, 0)]),
  ([176, 112, 170, 106, -140], [(3, 88), (80, -8), (2, 69), (4, 200), (158, -43), (60, -11), (923, -66), (831, -187), (939, -76), (905, -191), (819, 189), (932, -54), (887, 5), (213, -24), (40, -23), (216, -39), (41, -38), (208, 188), (182, 89), (1007, 173), (14, -119), (183, -118), (400, 109), (85, -17), (34, -18), (492, 183), (13, 0)]),
  ([112, -140, 27, -192, 106, -137, -120], [(8, -170), (1008, 176), (16, -119), (2, 69), (213, -24), (681, 189), (932, -54), (887, 5), (124, -25), (675, 110), (202, 109), (3, 88), (85, -17), (934, -107), (837, -85), (680, -118), (888, 182), (185, 183), (13, 0)]),
  ([-140, -137, -192, -184, 27, -120], [(3, 88), (80, -8), (4, 200), (7, -106), (1009, 112), (5, -134), (8, -170), (916, 5), (85, -17), (34, -18), (11, -183), (185, -182), (629, 118), (77, -85), (630, 119), (14, -173), (2, 69), (201, 67), (16, -176), (198, -38), (409, 0)]),
  ([176, -137, 199, 140], [(2, 69), (216, -39), (4, 200), (60, -11), (915, 112), (11, -183), (979, 192), (155, -42), (771, -196), (159, -44), (56, -4), (1003, -169), (459, 178), (243, -41), (580, -198), (774, 0)]),
  ([183, -176, -138, 31, 30, 119, 199], [(4, 200), (287, -27), (979, 192), (632, 18), (3, 88), (85, -17), (943, -97), (321, -39), (1001, 120), (10, -134), (935, -135), (155, -42), (771, -196), (840, -170), (950, -204), (850, -182), (912, 118), (275, -24), (681, 189), (890, 153), (868, 184), (996, 148), (9, -106), (250, 0)]),
  ([-137, -184, 199], [(3, 88), (80, -8), (1006, 120), (124, -25), (2, 69), (4, 200), (158, -43), (153, -42), (797, 192), (287, -27), (1010, -140), (1011, 176), (94, -30), (10, -134), (215, -31), (696, 138), (16, -119), (1012, 183), (11, -112), (213, -24), (675, 110), (157, -35), (60, -11), (923, -66), (828, -151), (939, -76), (903, -155), (818, 153), (107, -18), (933, -86), (883, 147), (15, -109), (202, -5), (996, 148), (9, -106), (947, -159), (882, 152), (90, -23), (388, -60), (394, 0)]),
  ([-153, 152, 134, 106], [(110, -24), (207, -5), (489, 0)])
]

private lemma splice_batch2_valid : verifyRUPBatch spliceDB1 spliceBatch2 = true := by
  decide

private def spliceDB2 : ClauseDB := pushBatch spliceDB1 spliceBatch2

private def spliceBatch3 : List (List Int × List (Nat × Int)) :=
[
  ([-183, -176, -184, 199], [(2, 69), (0, -2), (920, -47), (4, 200), (287, -27), (3, 88), (1013, -137), (257, -34), (158, -43), (152, -42), (797, 192), (635, 156), (227, -32), (80, -8), (130, -40), (159, -44), (780, 197), (535, 173), (981, -24), (157, -35), (1001, 120), (124, -25), (107, -18), (608, 147), (15, -109), (533, -154), (685, -152), (10, -134), (512, 148), (9, -106), (1014, -153), (60, -11), (923, -66), (12, -112), (487, 119), (14, -140), (828, -151), (671, -105), (934, -107), (802, -51), (939, -76), (903, -155), (672, -114), (803, -67), (809, 0)]),
  ([31, 106, -173, 137, 134, 196], [(4, 200), (99, -38), (159, -44), (740, -195), (758, -170), (916, 5), (843, 138), (203, 0)]),
  ([-31, -173, -156], [(2, 69), (215, 140), (297, 119), (14, 0)]),
  ([-140, 106, 199, -184], [(4, 200), (158, -43), (153, -42), (797, 192), (227, -32), (287, -27), (1006, 120), (1010, -137), (3, 88), (80, -8), (130, -40), (159, -44), (780, 197), (535, 173), (14, -119), (321, -39), (8, -170), (317, -38), (257, -34), (635, 156), (981, -24), (681, 189), (765, 188), (924, -52), (859, 5), (85, -17), (927, -83), (680, -118), (861, 182), (1017, -31), (512, 148), (985, -112), (1008, 176), (1015, -183), (185, 0)]),
  ([106, -184, 199], [(2, 69), (1018, -140), (215, -31), (227, -32), (1013, -137), (3, 88), (80, -8), (130, -40), (4, 200), (159, -44), (780, 197), (535, 173), (60, -11), (512, 148), (985, -112), (915, 176), (1006, 120), (10, -134), (257, -34), (153, -42), (1015, -183), (643, -147), (707, -196), (1016, 0)]),
  ([-184, 199], [(2, 69), (1019, 106), (7, -140), (215, -31), (4, 200), (60, -11), (3, 88), (80, -8), (1013, -137), (227, -32), (512, 148), (9, -176), (915, 112), (5, -134), (78, -5), (6, -170), (497, -196), (159, -44), (56, -4), (257, -34), (130, -40), (780, 197), (535, 173), (984, 169), (448, 51), (456, 133), (923, -66), (833, -194), (708, 0)]),
  ([140, 176, 199, -112], [(1, -9), (3, 88), (1011, -137), (257, -34), (122, -19), (1020, -184), (979, 192), (155, -42), (621, -148), (85, -17), (599, 182), (645, 146), (725, 32), (4, 200), (159, -44), (730, 195), (80, -8), (925, -58), (865, 173), (12, -147), (226, -89), (520, -174), (55, -40), (2, 69), (56, -4), (60, -11), (864, 67), (984, 169), (1004, 120), (20, -141), (172, -29), (348, 133), (126, -138), (450, 59), (923, -66), (833, -194), (224, -172), (523, 0)]),
  ([-183, -112, 148, -195, 184], [(97, -30), (11, -137), (3, 88), (80, -8), (443, 173), (107, -18), (257, -34), (122, -19), (604, 89), (606, 147), (12, 0)]),
  ([176, -112, 199], [(3, 88), (1020, -184), (199, -38), (1021, 140), (1004, 120), (8, -170), (2, 69), (216, -39), (85, -17), (979, 192), (155, -42), (599, 182), (751, 183), (122, -19), (621, -148), (4, 200), (159, -44), (759, 195), (1022, 0)]),
  ([-112, 199], [(3, 88), (1020, -184), (199, -38), (4, 200), (159, -44), (85, -17), (979, 192), (155, -42), (599, 182), (759, 195), (97, -30), (1023, 176), (1004, 120), (10, -134), (122, -19), (621, -148), (1022, -183), (185, -5), (441, 170), (935, -135), (320, -39), (771, -196), (840, 31), (2, 69), (8, -140), (215, 0)]),
  ([-140, 134, -120, 27, -192, 112, -195, 30, -182, 38], [(8, -170), (441, 5), (78, -106), (1009, -137), (3, 88), (80, -8), (1, -9), (320, -39), (751, 183), (13, -109), (202, -110), (2, 69), (213, -24), (182, 89), (480, 119), (14, -173), (443, 0)]),
  ([137, -176, 148, -89, -152], [(90, -23), (3, 88), (80, -8), (434, 109), (104, -18), (257, -34), (606, 147), (15, 0)]),
  ([194, 140, 30, -120, 37, -138, 197, -72], [(4, 200), (159, -44), (822, 198), (969, 141), (217, -39), (112, -31), (709, 196), (762, 169), (20, 0)]),
  ([-176, 199], [(1, -9), (2, 69), (1024, -112), (213, -24), (3, 88), (1020, -184), (199, -38), (4, 200), (159, -44), (85, -17), (979, 192), (155, -42), (599, 182), (759, 195), (1001, 120), (10, -134), (320, -39), (97, -30), (287, -27), (1025, -140), (215, -31), (699, 196), (771, 183), (122, -19), (944, -99), (880, 89), (621, -148), (157, -35), (60, -11), (923, -66), (828, -151), (939, -76), (903, -155), (818, 153), (947, -159), (882, 152), (1026, 137), (16, -119), (480, 110), (104, -18), (491, 147), (15, -109), (202, -5), (190, -12), (80, -8), (90, -23), (394, 60), (398, 106), (125, -32), (530, 154), (896, 72), (58, -7), (71, -37), (522, 138), (801, -197), (1027, 194), (68, -29), (353, 136), (23, -113), (386, 70), (391, 141), (851, 67), (169, -22), (352, 108), (25, 0)]),
  ([-194, -152, 12, 23, -120, -183, 176, 197, 32], [(68, -29), (693, 136), (23, -113), (2, 69), (56, -4), (74, -37), (350, 169), (20, -141), (436, 0)]),
  ([194, -120, -67, -174, 197, 176, -140], [(2, 69), (60, -11), (244, -41), (551, 177), (67, -29), (4, 200), (159, -44), (695, -136), (870, 133), (22, 0)]),
  ([-137, 12, 23, -120, -183, 176, 197, -194, 109], [(3, 88), (80, -8), (401, 152), (125, -32), (1029, 0)]),
  ([199], [(2, 69), (56, -4), (3, 88), (80, -8), (4, 200), (158, -43), (60, -11), (923, -66), (1024, -112), (1028, -176), (831, -187), (939, -76), (905, -191), (819, 189), (1020, -184), (199, -38), (915, 140), (1006, 120), (8, -170), (949, -203), (889, 188), (191, -12), (1008, 106), (86, -23), (216, -39), (85, -17), (979, 192), (155, -42), (599, 182), (751, 183), (159, -44), (801, -197), (858, 67), (78, -5), (13, -109), (382, 60), (473, 174), (1030, 194), (1031, -137), (122, -19), (621, -148), (512, 32), (74, -37), (350, 169), (134, -33), (944, -99), (880, 89), (1007, 173), (129, -40), (951, 198), (965, 177), (22, -133), (223, -59), (124, -25), (511, 190), (898, 72), (58, -7), (252, -18), (257, -34), (606, 147), (27, -108), (343, -105), (354, 172), (24, -113), (169, -22), (346, 0)]),
  ([137, 18, 176, -140, -120, 141, 33, 197, 109], [(2, 69), (216, -39), (8, -170), (4, 200), (3, 88), (80, -8), (917, 173), (99, -38), (60, -11), (157, -35), (124, -25), (533, -154), (737, 32), (225, -73), (325, -41), (552, 178), (764, 177), (67, -29), (29, -7), (299, 72), (499, 57), (501, 108), (122, -19), (127, -148), (257, -34), (14, -119), (611, 89), (616, 147), (27, 0)]),
  ([-183, 197, -169, 176, -120, 33, -140], [(2, 69), (56, -4), (107, -18), (20, -141), (13, -109), (1033, 137), (200, -38), (125, -32), (4, 200), (159, -44), (94, -30), (700, 143), (713, 198), (965, 177), (1032, 199), (149, -34), (726, 148), (21, -105), (70, -37), (8, -170), (742, 167), (60, -11), (923, -66), (806, 67), (18, -113), (169, -22), (11, -112), (346, 0)]),
  ([183, 29, -120, 176, -140, 33, -169], [(8, -170), (116, -39), (1032, 199), (156, -42), (3, 88), (841, 174), (768, 184), (7, -106), (1008, 112), (80, -8), (787, 196), (5, -134), (316, -38), (785, -182), (409, 173), (298, -31), (85, -17), (936, -171), (838, -85), (892, 146), (251, -18), (498, 147), (12, 0)]),
  ([-112, -140, 32, -183], [(3, 88), (13, -109), (254, -27), (4, 200), (80, -8), (11, -137), (917, 173), (14, -119), (107, -18), (534, -154), (157, -35), (512, 148), (712, 156), (12, -147), (631, 0)]),
  ([-194, 176, -120], [(2, 69), (60, -11), (68, -29), (366, 140), (303, -33), (56, -4), (74, -37), (350, 169), (1035, 183), (1034, 197), (128, -32), (1036, -112), (3, 88), (8, -170), (1008, 106), (7, -184), (199, -38), (122, -19), (536, 148), (20, -141), (966, -26), (742, 167), (923, -66), (806, 67), (18, -113), (544, 0)]),
  ([112, 176, -120], [(0, -2), (2, 69), (60, -11), (4, 200), (915, 140), (1037, -194), (355, 37), (69, -167), (32, -38), (56, -4), (8, -170), (173, -51), (341, 67), (381, 177), (269, -22), (346, 105), (1032, 199), (248, -16), (1008, 106), (7, -184), (177, -87), (3, 88), (122, -19), (149, -34), (67, -29), (722, 145), (583, 148), (21, 0)]),
  ([-140, 176, -120], [(0, -2), (1038, 112), (2, 69), (56, -4), (60, -11), (1037, -194), (355, 37), (70, -169), (216, -39), (1032, 199), (248, -16), (149, -34), (67, -29), (722, 145), (8, -170), (173, -51), (69, -167), (32, -38), (341, 67), (381, 177), (22, -133), (337, -131), (356, 82), (357, 84), (460, 183), (1036, 32), (222, -57), (3, 88), (80, -8), (65, -22), (4, 200), (157, -35), (734, 151), (362, 103), (13, -109), (372, 0)]),
  ([-177, 198, -120], [(84, -12), (2, 69), (22, -133), (238, -33), (557, 141), (140, -41), (953, 0)]),
  ([-141, 198, -120], [(2, 69), (20, -169), (243, -41), (953, 0)]),
  ([169, -112, -196, 177, 198, 176], [(0, -2), (2, 69), (243, -41), (804, -131), (3, 88), (56, -4), (350, 37), (69, -167), (32, -38), (60, -11), (551, -67), (341, 51), (380, 170), (6, -148), (197, -30), (379, 134), (554, -140), (1021, 199), (4, 200), (159, -44), (799, -194), (248, -16), (72, -181), (156, -42), (122, -19), (313, 145), (583, 87), (587, 184), (5, 0)]),
  ([148, 140, 141, 177, -196, -112], [(115, -31), (1024, 199), (149, -34), (3, 88), (122, -19), (642, 184), (5, -134), (197, -30), (705, 195), (926, -68), (866, 12), (2, 69), (704, -142), (941, -144), (815, 33), (37, 0)]),
  ([176, -120], [(0, -2), (4, 200), (1038, 112), (2, 69), (159, -44), (1037, -194), (60, -11), (939, -76), (1039, -140), (906, -198), (820, 196), (1040, -177), (1042, 169), (1041, -141), (1043, 148), (18, -113), (918, 12), (188, -167), (230, 51), (6, -170), (380, 38), (3, 88), (187, -131), (290, -30), (379, 134), (5, -184), (199, 0)]),
  ([141, -89, 178, -148, -176, 12, 177], [(139, -41), (558, -70), (4, 200), (918, 113), (9, -106), (411, 5), (2, 69), (56, -4), (18, -169), (459, 39), (36, 38), (3, 88), (71, -37), (159, -44), (581, -198), (747, 194), (68, -29), (365, 133), (17, -184), (199, 0)]),
  ([-148, -112, 177, -120], [(1044, 176), (0, -2), (4, 200), (9, -106), (10, -134), (6, -170), (916, 5), (3, 88), (182, 89), (206, -178), (2, 69), (102, -13), (39, -12), (1045, 141), (20, -169), (181, -167), (201, 67), (381, 38), (158, -43), (52, -23), (56, -4), (459, 39), (1024, 199), (322, 147), (15, -109), (80, -8), (318, 152), (434, 137), (1, -9), (202, -110), (53, -24), (480, 119), (16, 0)])
]

private lemma splice_batch3_valid : verifyRUPBatch spliceDB2 spliceBatch3 = true := by
  decide

private def spliceDB3 : ClauseDB := pushBatch spliceDB2 spliceBatch3

private def spliceMidTail : ClauseDB :=
[
  [
    [-104],
    [-132],
    [-168],
    [-53],
    [-54],
    [-86],
    [-107],
    [-135],
    [-171],
    [-63],
    [-90],
    [-76],
    [-78],
    [-144],
    [-180],
    [-97],
    [-99],
    [-124],
    [-125],
    [-159],
    [-163],
    [-203],
    [-204],
    [197, -169, 33, 198, 184, 40, 199],
    [191, 198, 199, 192],
    [-141, -120, 198, 41],
    [-177, 141, 198, -120],
    [196, 169, -188, 140, -133, -148, 198],
    [-196, -33, -120, -148, 26, -191, 23, -173, 195, 34, 199],
    [-33, -148, 199, -188, 34, -120, -173],
    [196, -118, -173, -148, 33, 198, 41],
    [-120, 198, 38, 34, 199, -173, -121, 182, -191, 185]
  ],
  [
    [-147, -148, 181, 120, 184, -188, 26, -191, -173],
    [198, 192, 199],
    [196, -188, -148, 39, 113, 23, -198, -173, 18, -156, 199],
    [26, 120, -148, 184, 181, -188, -147, -173, 113],
    [120, -148, 113, 199, 39, 18, 192],
    [176, 177, 38, -120, -198],
    [-26, -120, 38, -148, 141],
    [-140, -148, 27, -169, 192, -42, -120],
    [-148, -169, 192, 199],
    [140, -120, 30, 141, -198],
    [-169, 192, 199],
    [148, 134, 169, 84, 38, -120, 31, 85, 34],
    [-176, 119, 169, 183, 84, -120, 38, 170, 31, 85, 34, 185],
    [-140, -120, -198, 169, 34, -42, -156],
    [-177, 16, 84, 34, -173, 31, 134, 169, -120],
    [-120, 169, 20, -149, -198, -42, 34, -156],
    [-176, 5, 169, 181, -148, -173, 120, 184, 33, -188, 24, -118, 38, 177],
    [177, 31, 169, 120, 33, -188, -118, 34, -148, -42, -156, 20, -149, 41],
    [105, -42, -148, -156, 120, 192, 169],
    [192, 199],
    [-31, -173, 120, -184, 27],
    [-24, -156, -173],
    [-140, 24, 27, 120, -184, -173],
    [119, -148, 38, 140, 169, 27, -192, 24, 120],
    [176, 34, -173, 199, 140, 169],
    [-112, 137, 32, 31, -148, 106, -173, -184],
    [177, 189, 24, 106, -184, 30, 12, -195, 38, -176],
    [170, -148, 169, 38, 23, -184, 24, 30, 12, -195, -176, 5],
    [-148, -173, 199, 169, 120],
    [176, 91, -137, 41, 42, 140],
    [24, -137, 169, -192, 27, -34, 120, -173],
    [-173, 169, 120, 199]
  ],
  [
    [-176, 134, 183, -192, 27, 120, -137],
    [-112, 169, 199, 120],
    [176, 112, -118, -184, -197, 23, 169],
    [169, 120, 199],
    [148, -153, -176, -184, 199],
    [140, 112, 23, -169, -176, 199, -184],
    [112, -176, 120, 199],
    [24, -140, -197, 27, 120, -184, -176],
    [-137, -176, -192, 27, 120, -112],
    [-176, 120, 199],
    [137, 120, 199],
    [140, -169, 199, -137, 176],
    [-112, 120, 199],
    [-34, -184, 23, 12, 141, -84, -118],
    [120, 199],
    [173, 39, 170, -140, 38, -188, -89],
    [176, 112, 170, 106, -140],
    [112, -140, 27, -192, 106, -137, -120],
    [-140, -137, -192, -184, 27, -120],
    [176, -137, 199, 140],
    [183, -176, -138, 31, 30, 119, 199],
    [-137, -184, 199],
    [-153, 152, 134, 106],
    [-183, -176, -184, 199],
    [31, 106, -173, 137, 134, 196],
    [-31, -173, -156],
    [-140, 106, 199, -184],
    [106, -184, 199],
    [-184, 199],
    [140, 176, 199, -112],
    [-183, -112, 148, -195, 184],
    [176, -112, 199]
  ],
  [
    [-112, 199],
    [-140, 134, -120, 27, -192, 112, -195, 30, -182, 38],
    [137, -176, 148, -89, -152],
    [194, 140, 30, -120, 37, -138, 197, -72],
    [-176, 199],
    [-194, -152, 12, 23, -120, -183, 176, 197, 32],
    [194, -120, -67, -174, 197, 176, -140],
    [-137, 12, 23, -120, -183, 176, 197, -194, 109],
    [199],
    [137, 18, 176, -140, -120, 141, 33, 197, 109],
    [-183, 197, -169, 176, -120, 33, -140],
    [183, 29, -120, 176, -140, 33, -169],
    [-112, -140, 32, -183],
    [-194, 176, -120],
    [112, 176, -120],
    [-140, 176, -120],
    [-177, 198, -120],
    [-141, 198, -120],
    [169, -112, -196, 177, 198, 176],
    [148, 140, 141, 177, -196, -112],
    [176, -120],
    [141, -89, 178, -148, -176, 12, 177],
    [-148, -112, 177, -120]
  ]
]

private def spliceMidDB : ClauseDB := spliceDB.take 29 ++ spliceMidTail

private lemma spliceDB3_eq : spliceDB3 = spliceMidDB := by
  decide

private def spliceBatch4 : List (List Int × List (Nat × Int)) :=
[
  ([-141, -184, 177, -120], [(2, 69), (19, -105), (236, -26), (4, 200), (56, -4), (20, -169), (914, 133), (17, -113), (83, -12), (574, -191), (158, -43), (60, -11), (1044, 176), (542, 67), (544, 112), (71, -37), (367, -187), (678, 0)]),
  ([12, 169, -184, -176, 141, 177], [(71, -37), (4, 200), (159, -44), (139, -41), (581, -198), (747, 194), (68, -29), (918, 113), (17, -133), (2, 69), (56, -4), (365, 0)]),
  ([-12, -184, -120, -131], [(4, 200), (157, -35), (92, -30), (187, 140), (1039, 176), (10, -134), (2, 69), (81, -67), (201, -5), (7, -106), (440, -152), (8, -170), (441, -195), (736, 0)]),
  ([148, 177, -120], [(2, 69), (56, -4), (4, 200), (157, -35), (3, 88), (197, -30), (1032, 199), (149, -34), (122, -19), (642, 184), (1047, -141), (1044, 176), (10, -134), (811, 131), (1049, -12), (444, -195), (736, 152), (926, -68), (854, 113), (17, -133), (66, -29), (348, 140), (929, -132), (835, -70), (180, -5), (411, 106), (7, 0)]),
  ([12, -184, -148, -176, 141, 177], [(4, 200), (918, 113), (1048, 169), (18, 0)]),
  ([-184, 177, -120], [(0, -2), (1050, 148), (1044, 176), (1047, -141), (1051, 12), (1046, -112), (186, -103), (81, -67), (314, -38), (966, -26), (47, -23), (2, 69), (230, 51), (9, -106), (376, 0)]),
  ([-12, 112, -120, -148, 38], [(0, -2), (186, -103), (83, -141), (966, -26), (47, -23), (2, 69), (230, 51), (1038, 176), (9, -106), (376, 0)]),
  ([141, 177, -120], [(1044, 176), (139, -41), (3, 88), (1052, -184), (199, -38), (2, 69), (60, -11), (1050, 148), (1046, -112), (966, -26), (547, 191), (781, 188), (213, -24), (9, -106), (946, -125), (863, 189), (0, -2), (1053, -12), (71, -37), (743, 167), (375, 67), (544, 113), (18, -169), (265, -22), (4, 200), (157, -35), (338, 103), (88, -23), (181, -5), (10, -134), (432, -152), (652, 151), (923, -66), (828, 140), (411, 70), (422, 170), (8, 0)]),
  ([177, -120], [(1044, 176), (71, -37), (3, 88), (1052, -184), (199, -38), (743, 167), (2, 69), (56, -4), (921, -50), (1054, 141), (20, -169), (805, 51), (1050, 148), (9, -106), (168, -22), (4, 200), (157, -35), (0, -2), (60, -11), (83, -12), (542, 67), (1046, -112), (338, 103), (192, -23), (75, -5), (10, -134), (432, -152), (652, 151), (923, -66), (828, 140), (144, -27), (122, -19), (1032, 199), (156, -42), (620, 192), (425, 195), (95, -30), (85, -17), (599, 182), (1025, 0)]),
  ([-141, -120], [(1032, 199), (149, -34), (1055, 177), (4, 200), (158, -43), (1044, 176), (71, -37), (20, -169), (2, 69), (56, -4), (22, -133), (368, -194), (788, 187), (921, -50), (830, 105), (21, -148), (3, 88), (122, -19), (19, -184), (642, 0)]),
  ([30, -120], [(2, 69), (1055, 177), (22, -133), (238, -33), (102, -13), (84, -12), (1056, -141), (1044, 176), (10, -134), (420, -70), (561, -142), (60, -11), (539, 67), (548, 140), (716, 31), (421, 195), (8, -170), (296, 0)]),
  ([-120], [(0, -2), (1057, 30), (1055, 177), (22, -133), (194, -51), (2, 69), (56, -4), (3, 88), (197, 148), (21, -105), (336, -103), (4, 200), (157, -35), (51, -23), (341, 67), (378, 113), (1044, 176), (71, -37), (294, 188), (9, -106), (319, -39), (431, 167), (31, -29), (348, 140), (8, -170), (744, 169), (18, 0)]),
  ([133, 29, 155, 105], [(2, 69), (236, -26), (4, 200), (157, -35), (60, -11), (56, -4), (348, 140), (546, 112), (364, -151), (677, 0)]),
  ([-140, -182, 39, 38, -148, 155, 26], [(2, 69), (60, -11), (546, 112), (127, -32), (1036, -183), (185, -5), (6, -170), (3, 88), (85, -17), (428, 85), (474, 0)]),
  ([-30, 113, -177, 155, 39], [(84, -12), (1032, 199), (293, 182), (100, -38), (3, 88), (197, 148), (2, 69), (21, -105), (236, -26), (1060, -140), (195, -67), (60, -11), (555, 176), (0, -2), (374, -103), (4, 200), (97, -195), (271, -23), (31, -29), (1059, 133), (289, 51), (376, 106), (9, 0)]),
  ([106, -188, -148, 105, 113], [(2, 69), (56, -4), (91, -23), (810, 103), (62, -22), (346, 112), (179, -5), (433, 170), (6, 0)]),
  ([-169, 141, -177, -148], [(3, 88), (80, -8), (2, 69), (56, -4), (21, -105), (84, -12), (18, -113), (236, -26), (556, 191), (1058, -120), (193, -23), (419, 188), (1062, 106), (9, -176), (268, -22), (346, 112), (100, -38), (6, -170), (116, -39), (85, -17), (1032, 199), (156, -42), (78, -5), (573, -155), (1061, -30), (386, 70), (391, 134), (5, -184), (599, 182), (751, 183), (11, -137), (4, 200), (157, -35), (686, -152), (405, -109), (510, 25), (122, -19), (944, -99), (880, 89), (70, -37), (347, 187), (644, -192), (745, 181), (826, 87), (59, -7), (127, -32), (0, -2), (647, 103), (652, 151), (735, 131), (373, 57), (503, 136), (28, -119), (221, 0)]),
  ([-106, 189, -148, -191], [(133, -26), (2, 69), (60, -11), (9, -176), (572, 112), (78, -5), (216, -39), (475, 170), (6, 0)]),
  ([-170, 189, 106, -148], [(79, -5), (2, 69), (6, -112), (213, -24), (469, 0)]),
  ([112, -133, 38, 106, 189, 26], [(4, 200), (158, -43), (2, 69), (213, -24), (690, -188), (3, 88), (85, -17), (1032, 199), (156, -42), (60, -11), (545, 114), (673, 191), (789, 177), (84, -12), (1058, -120), (193, -23), (419, 113), (17, -184), (599, 182), (122, -19), (644, -192), (757, 0)]),
  ([24, -133, 38, 106, 189, 105], [(4, 200), (158, -43), (690, -188), (3, 88), (85, -17), (1032, 199), (156, -42), (0, -2), (2, 69), (56, -4), (454, -51), (336, -103), (1058, -120), (193, -23), (341, 67), (378, 113), (17, -184), (599, 182), (122, -19), (644, -192), (757, 0)]),
  ([169, 105, 38, -148], [(4, 200), (2, 69), (56, -4), (914, 133), (931, -53), (886, -189), (158, -43), (921, -50), (830, -187), (819, 191), (1064, -106), (236, -26), (1066, 112), (111, -31), (1067, 24), (3, 88), (1058, -120), (193, -23), (35, -5), (53, -39), (1065, -170), (458, -51), (495, 134), (273, -188), (80, -8), (1, -9), (44, -25), (214, -89), (507, 60), (109, -110), (509, 109), (662, 190), (791, 174), (122, -19), (938, -90), (872, 184), (5, 0)]),
  ([184, -152, -141, -112, -189, -187], [(73, -37), (1024, 199), (156, -42), (3, 88), (122, -19), (1056, -120), (644, -192), (745, 181), (944, -99), (826, 87), (59, -7), (120, -39), (770, 183), (25, -108), (11, -137), (277, -25), (502, 0)]),
  ([-148, -177], [(84, -12), (21, -105), (100, -38), (1068, 169), (18, -113), (3, 88), (1058, -120), (193, -23), (419, 188), (1062, 106), (78, -5), (2, 69), (56, -4), (463, 51), (236, -26), (556, 191), (9, -176), (268, -22), (346, 112), (1063, 141), (418, 152), (1064, 189), (347, 187), (1069, 184), (5, -134), (171, -29), (7, -140), (60, -11), (366, -194), (4, 200), (159, -44), (0, -2), (541, 67), (339, 131), (95, -30), (6, -170), (441, -195), (694, 0)]),
  ([-188, -112, 140, -177, -89, -147], [(146, -34), (1070, -148), (3, 88), (122, -19), (1058, -120), (12, -173), (278, -25), (27, -108), (528, -87), (640, -145), (233, -14), (65, -22), (650, 115), (524, 94), (617, 149), (721, 29), (84, -12), (2, 69), (60, -11), (91, -23), (80, -8), (435, 109), (15, -176), (555, 67), (214, -24), (1, -9), (521, 110), (664, 105), (1024, 199), (324, -40), (515, 184), (19, -141), (172, 0)]),
  ([-112, -106, -177, 24], [(2, 69), (56, -4), (84, -12), (86, -23), (3, 88), (80, -8), (78, -5), (1024, 199), (149, -34), (1070, -148), (122, -19), (642, 184), (5, -134), (7, -140), (215, -31), (85, -17), (597, 146), (427, 85), (471, 147), (12, -173), (415, 73), (100, -38), (251, -18), (603, 89), (1071, -188), (410, -109), (417, 113), (17, -133), (324, -40), (197, -30), (4, 200), (157, -35), (1058, -120), (641, -156), (701, 152), (434, 137), (516, 197), (24, -172), (288, -29), (348, 0)]),
  ([-106, -177], [(3, 88), (80, -8), (4, 200), (2, 69), (60, -11), (108, -24), (1072, -112), (1032, 199), (149, -34), (1070, -148), (122, -19), (642, 184), (7, -140), (915, 176), (1058, -120), (641, -156), (157, -35), (923, -66), (828, -151), (727, -145), (939, -76), (903, -155), (728, -149), (817, 147), (15, -109), (944, -99), (879, 89), (197, -30), (85, -17), (597, 146), (701, 152), (1026, 137), (16, -119), (221, -25), (510, 0)]),
  ([-176, -89, -147, 148], [(3, 88), (197, -30), (1057, -120), (193, -23), (4, 200), (157, -35), (80, -8), (15, -109), (400, 118), (254, -27), (122, -19), (633, -156), (661, 152), (925, -58), (853, 137), (104, -18), (605, 119), (16, 0)]),
  ([-25, -188, -184, -140], [(1, -9), (44, -24), (3, 88), (123, -109), (254, -27), (124, -120), (278, 173), (982, 0)]),
  ([112, -177], [(100, -38), (4, 200), (158, -43), (140, -41), (3, 88), (1070, -148), (197, -30), (157, -35), (85, -17), (1032, 199), (149, -34), (597, 146), (122, -19), (1058, -120), (641, -156), (701, 152), (2, 69), (213, -24), (1073, -106), (946, -125), (856, 153), (884, 89), (948, -163), (885, 147), (1074, -176), (60, -11), (579, -191), (756, 188), (642, 184), (795, 198), (939, -76), (906, 140), (1075, -25), (27, -108), (529, 190), (794, -187), (674, 22), (84, -12), (555, 67), (113, -31), (67, -29), (528, -87), (640, -145), (703, 133), (17, -113), (169, 0)]),
  ([-177], [(1076, 112), (3, 88), (1070, -148), (197, -30), (1032, 199), (149, -34), (122, -19), (642, 184), (5, -134), (4, 200), (157, -35), (85, -17), (597, 146), (1058, -120), (641, -156), (701, 152), (1073, -106), (295, -31), (697, 147), (12, -173), (193, -23), (432, 5), (100, -38), (36, -39), (79, -170), (324, -40), (80, -8), (1, -9), (204, -174), (944, -99), (879, 89), (482, 183), (11, -137), (537, -197), (159, -44), (27, -108), (233, -14), (2, 69), (60, -11), (84, -12), (415, 73), (514, 179), (1074, -176), (564, 72), (58, -7), (277, -25), (502, -87), (506, 57), (513, 172), (779, 194), (923, -66), (833, 140), (434, 109), (438, 188), (1007, 0)]),
  ([-112, 148, -140, -184], [(1, -9), (3, 88), (197, -30), (4, 200), (157, -35), (85, -17), (7, -106), (1018, 199), (149, -34), (597, 146), (122, -19), (1057, -120), (641, -156), (701, 152), (924, -52), (5, -134), (852, 5), (184, 147), (12, -173), (204, -174), (2, 69), (182, 89), (1074, -176), (216, -39), (482, 183), (1036, 32), (13, -109), (300, 0)])
]

private lemma splice_batch4_valid : verifyRUPBatch spliceMidDB spliceBatch4 = true := by
  decide

private def spliceDB4 : ClauseDB := pushBatch spliceMidDB spliceBatch4

private def spliceBatch5 : List (List Int × List (Nat × Int)) :=
[
  ([148, -140, -184], [(3, 88), (197, -30), (4, 200), (157, -35), (85, -17), (7, -106), (1018, 199), (149, -34), (597, 146), (122, -19), (1057, -120), (641, -156), (701, 152), (2, 69), (1078, -112), (213, -24), (946, -125), (856, 153), (884, 89), (948, -163), (885, 147), (1074, -176), (1008, 170), (98, -38), (1077, -177), (79, -5), (193, -23), (390, 188), (60, -11), (939, -76), (905, -191), (754, 41), (326, 113), (130, -40), (33, -37), (45, -14), (141, -179), (1075, -25), (327, 94), (525, 115), (526, 190), (923, -66), (831, -187), (777, 172), (24, 0)]),
  ([112, -188, -148, 176], [(91, -23), (2, 69), (60, -11), (858, 67), (81, -12), (1070, -177), (437, 113), (56, -4), (175, -37), (350, 169), (18, 0)]),
  ([-188, 176, -140, -184], [(2, 69), (102, -13), (101, -38), (930, -168), (1079, 148), (1080, 112), (6, -170), (1077, -177), (836, -70), (216, -39), (764, -178), (862, 114), (91, -23), (7, -106), (945, -124), (874, 113), (936, -171), (814, 169), (18, 0)]),
  ([176, -140, -184], [(4, 200), (157, -35), (3, 88), (1039, -120), (193, -23), (1081, -188), (684, 152), (2, 69), (102, -13), (928, -104), (7, -106), (158, -43), (689, -189), (216, -39), (792, 196), (772, -170), (1008, 112), (5, -134), (316, -38), (1077, -177), (439, -113), (834, -70), (272, -24), (666, -114), (855, 142), (294, -30), (947, -159), (875, 141), (65, -22), (647, 103), (649, 105), (19, 0)]),
  ([-112, -140, -184], [(1082, 176), (5, -134), (1078, 148), (127, -32), (1036, -183), (3, 88), (85, -17), (4, 200), (7, -106), (6, -170), (916, 5), (185, -182), (153, -42), (80, -8), (147, -34), (34, -18), (1018, 199), (637, 146), (77, -85), (638, 147), (15, -109), (1058, -120), (193, -23), (400, 118), (600, 192), (254, -27), (157, -35), (65, -22), (182, 89), (1077, -177), (206, -178), (2, 69), (102, -13), (39, -12), (1045, 141), (19, -105), (179, -103), (12, -173), (435, -188), (648, -187), (683, 151), (0, -2), (377, -57), (829, 137), (992, 0)]),
  ([109, -140, -184], [(3, 88), (80, -8), (1058, -120), (510, 25), (4, 200), (2, 69), (1083, -112), (213, -24), (254, -27), (1082, 176), (999, -197), (280, 0)]),
  ([-140, -184], [(1079, 148), (147, -34), (1082, 176), (1084, 109), (15, -147), (7, -106), (1018, 199), (13, -183), (639, 18), (87, -23), (2, 69), (1083, -112), (213, -24), (656, 110), (3, 88), (122, -19), (938, -90), (1058, -120), (867, 89), (104, 0)]),
  ([-109, 183, 24, -153, -176], [(1028, 199), (149, -34), (15, -147), (639, 18), (3, 88), (85, -17), (286, -27), (1058, -120), (596, 118), (114, -31), (706, 156), (122, -19), (944, -99), (910, 148), (9, -106), (250, 0)]),
  ([148, 32, -176, -138], [(211, -18), (1, -9), (3, 88), (122, -19), (519, 89), (1074, -147), (1028, 199), (149, -34), (606, 0)]),
  ([109, 24, -176, -153], [(1, -9), (3, 88), (80, -8), (1058, -120), (510, 25), (4, 200), (157, -35), (54, -32), (279, 138), (1087, 148), (9, -106), (220, -60), (517, 137), (249, -18), (254, -27), (507, 89), (605, 119), (16, 0)]),
  ([112, -176, -184], [(2, 69), (56, -4), (213, -24), (1085, -140), (215, -31), (4, 200), (157, -35), (60, -11), (923, -66), (828, -151), (939, -76), (903, -155), (818, 153), (1088, 109), (15, -147), (1020, 199), (149, -34), (706, 156), (3, 88), (122, -19), (944, -99), (1058, -120), (910, 148), (9, -106), (193, -23), (667, 152), (851, 67), (81, -12), (1076, -177), (1051, 141), (19, -105), (123, -25), (529, 190), (1086, 183), (107, -18), (491, 119), (26, -172), (267, -22), (346, 0)]),
  ([-148, -183, -176, -184], [(4, 200), (9, -106), (1089, 112), (5, -134), (6, -170), (916, 5), (2, 69), (102, -13), (39, -12), (3, 88), (80, -8), (11, -137), (127, -32), (1085, -140), (215, -31), (985, -173), (119, -39), (41, -38), (1070, -177), (408, -73), (414, -141), (182, 89), (206, -178), (1045, 0)]),
  ([-183, -176, -184], [(1089, 112), (11, -137), (1090, -148), (3, 88), (80, -8), (197, -30), (5, -134), (402, -60), (1, -9), (507, 89), (4, 200), (157, -35), (404, 146), (1015, 199), (149, -34), (122, -19), (1058, -120), (641, -156), (701, 152), (1026, 0)]),
  ([148, -176, -184], [(3, 88), (197, -30), (1089, 112), (5, -134), (2, 69), (1079, -140), (215, -31), (85, -17), (1020, 199), (149, -34), (597, 146), (697, 147), (122, -19), (944, -99), (879, 89), (1074, 0)]),
  ([-176, -184], [(1089, 112), (5, -134), (1091, -183), (3, 88), (85, -17), (4, 200), (1092, 148), (9, -106), (6, -170), (916, 5), (185, -182), (153, -42), (80, -8), (147, -34), (34, -18), (1020, 199), (637, 146), (77, -85), (638, 147), (15, -109), (1058, -120), (193, -23), (400, 118), (600, 192), (254, -27), (157, -35), (65, -22), (182, 89), (1077, -177), (206, -178), (2, 69), (102, -13), (39, -12), (1045, 141), (19, -105), (179, -103), (12, -173), (435, -188), (648, -187), (683, 151), (0, -2), (377, -57), (829, 137), (992, 0)]),
  ([170, 183, -112, -174, 134, -196, 31], [(290, -30), (497, 5), (118, -39), (316, -38), (763, 173), (12, -147), (184, -146), (3, 88), (85, -17), (2, 69), (102, -13), (39, -12), (705, 195), (1077, -177), (444, 141), (751, -182), (424, -92), (445, 0)]),
  ([183, -184], [(4, 200), (2, 69), (60, -11), (1085, -140), (1093, -176), (915, 112), (130, -40), (216, -39), (778, 174), (5, -134), (153, -42), (1020, 199), (787, 196), (215, -31), (1094, 170), (6, -148), (1077, -177), (1043, 141), (316, -38), (939, -76), (906, -198), (1042, 169), (70, -37), (79, -5), (3, 88), (197, -30), (392, 195), (923, -66), (833, -194), (750, 167), (85, -17), (149, -34), (597, 146), (697, 147), (12, -173), (160, -7), (0, -2), (80, -8), (806, 67), (753, 41), (245, -73), (371, 57), (505, 172), (56, -4), (19, -105), (157, -35), (122, -19), (1058, -120), (641, -156), (701, 152), (924, -52), (852, 106), (108, -24), (849, 85), (103, -18), (246, -93), (451, 84), (455, 119), (26, 0)]),
  ([173, -112, 140, -196, 38, 137], [(121, -39), (3, 88), (80, -8), (446, -195), (766, 170), (6, -148), (197, -30), (1077, -177), (408, -73), (442, -141), (1043, 0)]),
  ([-184], [(1020, 199), (149, -34), (3, 88), (85, -17), (1095, 183), (107, -18), (4, 200), (2, 69), (60, -11), (1085, -140), (1093, -176), (915, 112), (159, -44), (923, -66), (833, -194), (939, -76), (906, -198), (820, 196), (5, -134), (316, -38), (11, -137), (1096, 173), (12, -147), (215, -31), (488, -85), (591, -146), (597, 148), (723, 30), (6, -170), (290, 0)]),
  ([113, -167, -114, 70], [(2, 69), (102, -13), (560, 12), (188, 176), (205, -5), (483, 106), (1032, 199), (149, -34), (3, 88), (122, -19), (1097, -184), (642, 148), (9, 0)]),
  ([170], [(2, 69), (56, -4), (3, 88), (1097, -184), (199, -38), (1077, -177), (812, 167), (4, 200), (158, -43), (85, -17), (1032, 199), (156, -42), (599, 182), (122, -19), (1058, -120), (644, -192), (757, 188), (102, -13), (930, -168), (836, -70), (949, -203), (876, -178), (862, 114), (1098, 113), (149, -34), (642, 148), (18, -169), (69, -37), (350, 176), (82, -12), (181, -5), (411, 106), (9, 0)]),
  ([134, -138, 31], [(3, 88), (1058, -120), (193, -23), (1099, 170), (1032, 199), (149, -34), (122, -19), (1097, -184), (642, 148), (6, -112), (98, -38), (4, 200), (158, -43), (85, -17), (156, -42), (599, 182), (644, -192), (757, 188), (1080, 176), (9, -106), (79, -5), (432, -152), (157, -35), (2, 69), (60, -11), (1077, -177), (284, -26), (545, 114), (231, -12), (387, 70), (389, 113), (660, 155), (939, -76), (903, 140), (1, -9), (478, 60), (388, 109), (213, -24), (467, 110), (518, 89), (619, 183), (13, 0)]),
  ([-173, 147], [(3, 88), (80, -8), (1099, 170), (1032, 199), (149, -34), (122, -19), (1097, -184), (642, 148), (6, -112), (99, -38), (4, 200), (158, -43), (129, -40), (1058, -120), (538, -190), (755, 188), (1080, 176), (79, -5), (9, -106), (2, 69), (213, -24), (117, -39), (469, 189), (767, 174), (938, -90), (872, 89), (104, -18), (193, -23), (60, -11), (1077, -177), (284, -26), (545, 114), (231, -12), (387, 70), (389, 113), (18, -169), (218, -7), (156, -42), (768, 183), (23, -136), (302, -32), (1, -9), (56, -4), (477, 59), (504, 138), (112, -31), (1100, 134), (465, 85), (468, 119), (16, -137), (93, -30), (397, 73), (527, 87), (531, 172), (26, -141), (403, 0)]),
  ([147], [(1, -9), (3, 88), (80, -8), (1101, -173), (1097, -184), (515, 40), (1099, 170), (79, -5), (1032, 199), (149, -34), (122, -19), (642, 148), (6, -112), (98, -38), (4, 200), (158, -43), (409, 182), (156, -42), (1058, -120), (644, -192), (757, 188), (1080, 176), (9, -106), (193, -23), (2, 69), (60, -11), (925, -58), (860, 109), (1077, -177), (408, -73), (281, -26), (545, 114), (231, -12), (383, 60), (384, 70), (389, 113), (18, -169), (228, -59), (56, -4), (213, -24), (467, 110), (518, 89), (937, -63), (895, -179), (162, -7), (619, 183), (23, -136), (344, -133), (13, -140), (215, -31), (457, -84), (476, 0)]),
  ([], [(2, 69), (56, -4), (1099, 170), (79, -5), (1102, 147), (146, -34), (3, 88), (122, -19), (1032, 199), (1097, -184), (642, 148), (6, -112), (98, -38), (4, 200), (158, -43), (85, -17), (156, -42), (599, 182), (1058, -120), (644, -192), (757, 188), (1080, 176), (9, -106), (193, -23), (60, -11), (1077, -177), (284, -26), (545, 114), (231, -12), (387, 70), (389, 113), (18, -169), (71, -37), (547, 191), (80, -8), (15, -109), (388, -60), (413, 73), (423, 173), (960, 181), (163, -7), (510, 25), (219, -72), (342, 59), (24, -172), (349, 0)])
]

private lemma splice_final_valid : verifyRUPProof spliceDB4 spliceBatch5 = true := by
  decide

/-- **The Rank-3 Two-by-Two Splice Theorem**:
In any matroid `M : Matroid α`, given independent pairs `{b₁, b₂}` and `{c₀, c₁}`, bases
`{c₀, b₁, z}` and `{u, c₁, b₂}`, and an arbitrary `3`-element basis `D = (d₀, d₁, d₂)` of `M`,
there exist swap flags `sb, sc : Bool` (selecting `(m₁, m₂) ∈ {(b₁, b₂), (b₂, b₁)}` and
`(q₀, q₁) ∈ {(c₀, c₁), (c₁, c₀)}`) and a permutation `σ ∈ S₃` of `D` such that
`{D (σ 0), m₁, z}`, `{q₀, D (σ 1), m₂}`, and `{u, q₁, D (σ 2)}` are all bases of `M`. -/
theorem rank3_2x2_splice {α : Type*} {M : Matroid α}
    {b1 b2 c0 c1 z u : α} (D : Fin 3 → α)
    (hb : NonPar M b1 b2) (hc : NonPar M c0 c1)
    (hL : IsBaseTriple M c0 b1 z) (hR : IsBaseTriple M u c1 b2)
    (hD : IsBaseTriple M (D 0) (D 1) (D 2)) :
    ∃ (sb sc : Bool) (σ : Equiv.Perm (Fin 3)),
      let m1 := if sb then b2 else b1
      let m2 := if sb then b1 else b2
      let q0 := if sc then c1 else c0
      let q1 := if sc then c0 else c1
      IsBaseTriple M (D (σ 0)) m1 z ∧
      IsBaseTriple M q0 (D (σ 1)) m2 ∧
      IsBaseTriple M u q1 (D (σ 2)) := by
  classical
  by_contra hnot
  let x : Fin 9 → α := ![b1, b2, c0, c1, z, u, D 0, D 1, D 2]
  have hxD : ∀ t : Fin 3, x (add6 t) = D t := by intro t; fin_cases t <;> rfl
  have hIb := indep_singleton_of_nonPar hb
  have hIc := indep_singleton_of_nonPar hc
  have hIL := indep_singleton_of_isBaseTriple hL
  have hIR := indep_singleton_of_isBaseTriple hR
  have hID := indep_singleton_of_isBaseTriple hD
  have hInd : ∀ i : Fin 9, M.Indep ({x i} : Set α) := by
    intro i; fin_cases i
    · exact hIb.1
    · exact hIb.2
    · exact hIc.1
    · exact hIc.2
    · exact hIL.2.2
    · exact hIR.1
    · exact hID.1
    · exact hID.2.1
    · exact hID.2.2
  have hdb0 : DBAllTrue (matroidEnv M x) spliceDB := by
    intro blk hblk cl hcl
    unfold spliceDB at hblk
    rw [List.mem_append, List.mem_singleton, List.mem_map] at hblk
    rcases hblk with rfl | ⟨codes, _, rfl⟩
    · rw [List.mem_append, List.mem_append] at hcl
      rcases hcl with (hinit | hneg) | hax
      · simp only [spliceInit, List.mem_cons, List.not_mem_nil, or_false] at hinit
        rcases hinit with rfl | rfl | rfl | rfl | rfl
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_neg_par]
          exact fun hp => hp.2.2 hb
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_neg_par]
          exact fun hp => hp.2.2 hc
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hL
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hR
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_pos_bas]; exact hD
      · unfold spliceNegClauses at hneg
        rw [List.mem_map] at hneg
        rcases hneg with ⟨⟨sb, sc, pD⟩, hcand, rfl⟩
        unfold spliceCandidates at hcand
        rw [List.mem_flatMap] at hcand
        rcases hcand with ⟨sb', _, hcand2⟩
        rw [List.mem_flatMap] at hcand2
        rcases hcand2 with ⟨sc', _, hcand3⟩
        rw [List.mem_map] at hcand3
        rcases hcand3 with ⟨pD', hpD, heq⟩
        cases heq
        obtain ⟨hD0, hD1, hD2⟩ := permOfTriple_apply pD hpD
        have hxm1 : x (if sb then 1 else 0) = (if sb then b2 else b1) := by cases sb <;> rfl
        have hxm2 : x (if sb then 0 else 1) = (if sb then b1 else b2) := by cases sb <;> rfl
        have hxq0 : x (if sc then 3 else 2) = (if sc then c1 else c0) := by cases sc <;> rfl
        have hxq1 : x (if sc then 2 else 3) = (if sc then c0 else c1) := by cases sc <;> rfl
        simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
          evalLit_neg_bas, hxD, hxm1, hxm2, hxq0, hxq1]
        by_cases h1 : IsBaseTriple M (D pD.1) (if sb then b2 else b1) z
        · by_cases h2 : IsBaseTriple M (if sc then c1 else c0) (D pD.2.1) (if sb then b1 else b2)
          · refine Or.inr (Or.inr (fun h3 => hnot ⟨sb, sc, permOfTriple pD, ?_⟩))
            dsimp only
            rw [hD0, hD1, hD2]
            exact ⟨h1, h2, h3⟩
          · exact Or.inr (Or.inl h2)
        · exact Or.inl h1
      · exact decodeAxClause_sound hD hInd hax
    · exact decodeAxClause_sound hD hInd hcl
  have hdb_step_0 : DBAllTrue (matroidEnv M x) spliceDB1 := verifyRUPBatch_sound spliceBatch1 spliceDB hdb0 splice_batch1_valid
  have hdb_step_1 : DBAllTrue (matroidEnv M x) spliceDB2 := verifyRUPBatch_sound spliceBatch2 spliceDB1 hdb_step_0 splice_batch2_valid
  have hdb_step_2 : DBAllTrue (matroidEnv M x) spliceDB3 := verifyRUPBatch_sound spliceBatch3 spliceDB2 hdb_step_1 splice_batch3_valid
  have hdb_mid : DBAllTrue (matroidEnv M x) spliceMidDB := spliceDB3_eq ▸ hdb_step_2
  have hdb_step_3 : DBAllTrue (matroidEnv M x) spliceDB4 := verifyRUPBatch_sound spliceBatch4 spliceMidDB hdb_mid splice_batch4_valid
  exact verifyRUPProof_sound spliceBatch5 spliceDB4 hdb_step_3 splice_final_valid

/-! ## Section 6: All-Length Circulant Rank-3 Rectangular Rota Decomposition -/

private def swap12 (b : Bool) : Equiv.Perm (Fin 3) :=
  if b then Equiv.swap 1 2 else Equiv.refl (Fin 3)

private def swap01 (b : Bool) : Equiv.Perm (Fin 3) :=
  if b then Equiv.swap 0 1 else Equiv.refl (Fin 3)

private lemma cycSub_zero_zero {K : ℕ} :
    cycSub (0 : Fin (K + 1)) 0 = 0 := by
  ext
  change ((0 + (K + 1) - 0 % (K + 1)) % (K + 1)) = 0
  simp

private lemma cycSub_one_one {K : ℕ} (hK : 1 ≤ K) :
    cycSub (⟨1, by omega⟩ : Fin (K + 1)) 1 = 0 := by
  ext
  change ((1 + (K + 1) - 1 % (K + 1)) % (K + 1)) = 0
  rw [Nat.mod_eq_of_lt (by omega : 1 < K + 1)]
  have h1 : 1 + (K + 1) - 1 = K + 1 := by omega
  rw [h1, Nat.mod_self]

private lemma cycSub_val_of_le {K : ℕ} (j : Fin (K + 1)) {s : ℕ} (hs : s ≤ j.1) :
    cycSub j s = ⟨j.1 - s, by omega⟩ := by
  ext
  dsimp [cycSub]
  have hs_mod : s % (K + 1) = s := Nat.mod_eq_of_lt (by omega)
  rw [hs_mod]
  have hsplit : j.1 + (K + 1) - s = (j.1 - s) + (K + 1) := by omega
  rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cycSub_zero_one {K : ℕ} (hK : 1 ≤ K) :
    cycSub (0 : Fin (K + 1)) 1 = ⟨K, by omega⟩ := by
  ext; dsimp [cycSub]
  rw [Nat.mod_eq_of_lt (by omega : 1 < K + 1)]
  have h1 : 0 + (K + 1) - 1 = K := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private lemma cycSub_zero_two {K : ℕ} (hK : 2 ≤ K) :
    cycSub (0 : Fin (K + 1)) 2 = ⟨K - 1, by omega⟩ := by
  ext; dsimp [cycSub]
  rw [Nat.mod_eq_of_lt (by omega : 2 < K + 1)]
  have h1 : 0 + (K + 1) - 2 = K - 1 := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private lemma cycSub_one_two {K : ℕ} (hK : 2 ≤ K) :
    cycSub (⟨1, by omega⟩ : Fin (K + 1)) 2 = ⟨K, by omega⟩ := by
  ext; dsimp [cycSub]
  rw [Nat.mod_eq_of_lt (by omega : 2 < K + 1)]
  have h1 : 1 + (K + 1) - 2 = K := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private def shiftPerm3 : Fin 3 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl (Fin 3),
    (Equiv.swap 1 2).trans (Equiv.swap 0 1),
    (Equiv.swap 0 1).trans (Equiv.swap 1 2)]

private lemma shiftPerm3_eval :
    shiftPerm3 0 0 = 0 ∧ shiftPerm3 2 1 = 0 ∧ shiftPerm3 1 2 = 0 ∧
    shiftPerm3 1 0 = 1 ∧ shiftPerm3 0 1 = 1 ∧ shiftPerm3 2 2 = 1 ∧
    shiftPerm3 2 0 = 2 ∧ shiftPerm3 1 1 = 2 ∧ shiftPerm3 0 2 = 2 := by
  decide

/-- **All-Length Circulant Rank-3 Rectangular Rota Decomposition**:
For every matroid `M : Matroid α` and every `n : ℕ`, any `n + 1` indexed `3`-element bases
`A : Fin (n + 1) → Fin 3 → α` of `M` admit row permutations `π : Fin (n + 1) → Equiv.Perm (Fin 3)`
such that every circulant diagonal window `s ↦ A (cycSub j s) (π (cycSub j s) s)` is a base of `M`. -/
theorem circulant_rank3_rectangular_rota {α : Type*} (M : Matroid α) :
    ∀ n : ℕ, HasCirculantBandDecomposition M 3 n
  | 0 => by
    intro A hA
    refine ⟨fun _ => Equiv.refl (Fin 3), fun j => ?_⟩
    have hj : j = 0 := Fin.ext (by omega)
    rw [hj]
    have hcyc : ∀ s : Fin 3, cycSub (0 : Fin 1) s.1 = 0 := fun _ => Fin.ext (by omega)
    simpa [hcyc] using hA 0
  | 1 => by
    intro A hA
    have h0 := (isBaseTriple_iff_fin3 (A 0)).mp (hA 0)
    have h1 := (isBaseTriple_iff_fin3 (A 1)).mp (hA 1)
    have h0' : IsBaseTriple M (A 0 1) (A 0 0) (A 0 2) := (isBaseTriple_perm h0).2.1
    have hsw01_0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
    have hsw01_1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    have hsw01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    have hsw12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hsw12_1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    have hsw12_2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    rcases rank3_symmetric_exchange h0' h1 with ⟨w0, w1⟩ | ⟨w0, w1⟩ | ⟨w0, w1⟩
    · refine ⟨![Equiv.refl (Fin 3), Equiv.swap 0 1], fun j => ?_⟩
      rw [isBaseTriple_iff_fin3]
      fin_cases j
      · simpa [cycSub, hsw01_1] using (isBaseTriple_perm w0).2.1
      · simpa [cycSub, hsw01_0, hsw01_2] using (isBaseTriple_perm w1).2.1
    · refine ⟨![Equiv.refl (Fin 3), Equiv.refl (Fin 3)], fun j => ?_⟩
      rw [isBaseTriple_iff_fin3]
      fin_cases j
      · simpa [cycSub] using (isBaseTriple_perm w0).2.1
      · simpa [cycSub] using (isBaseTriple_perm w1).2.1
    · refine ⟨![Equiv.refl (Fin 3), Equiv.swap 1 2], fun j => ?_⟩
      rw [isBaseTriple_iff_fin3]
      fin_cases j
      · simpa [cycSub, hsw12_1] using (isBaseTriple_perm w0).2.1
      · simpa [cycSub, hsw12_0, hsw12_2] using (isBaseTriple_perm w1).2.1
  | 2 => by
    intro A hA
    obtain ⟨π, hπ⟩ := chan_rank3_rotas_basis M A hA
    obtain ⟨e00, e21, e12, e10, e01, e22, e20, e11, e02⟩ := shiftPerm3_eval
    refine ⟨fun i => (shiftPerm3 i).trans (π i), fun j => ?_⟩
    rw [isBaseTriple_iff_fin3]
    have hj0 := (isBaseTriple_iff_fin3 _).mp (hπ 0)
    have hj1 := (isBaseTriple_iff_fin3 _).mp (hπ 1)
    have hj2 := (isBaseTriple_iff_fin3 _).mp (hπ 2)
    fin_cases j
    · simpa [cycSub, Equiv.trans_apply, e00, e21, e12] using (isBaseTriple_perm hj0).1
    · simpa [cycSub, Equiv.trans_apply, e10, e01, e22] using (isBaseTriple_perm hj1).2.1
    · simpa [cycSub, Equiv.trans_apply, e20, e11, e02] using (isBaseTriple_perm hj2).2.2.2.2
  | m + 3 => by
    intro A hA
    let N := m + 2
    have hIH := circulant_rank3_rectangular_rota M N (fun i => A i.castSucc) (fun i => hA i.castSucc)
    rcases hIH with ⟨π', hπ'⟩
    let a' : Fin (N + 1) → Fin 3 → α := fun i s => A i.castSucc (π' i s)
    have ha'_def : ∀ (k : ℕ) (hk : k < N + 1) (s : Fin 3),
        a' ⟨k, hk⟩ s = A ⟨k, by omega⟩ (π' ⟨k, hk⟩ s) := fun _ _ _ => rfl
    have hw : ∀ j : Fin (N + 1),
        IsBaseTriple M (a' (cycSub j 0) 0) (a' (cycSub j 1) 1) (a' (cycSub j 2) 2) :=
      fun j => (isBaseTriple_iff_fin3 _).mp (hπ' j)
    have h_c0_0 : cycSub (0 : Fin (N + 1)) 0 = 0 := cycSub_zero_zero
    have h_c0_1 : cycSub (0 : Fin (N + 1)) 1 = ⟨N, by omega⟩ := cycSub_zero_one (by omega)
    have h_c0_2 : cycSub (0 : Fin (N + 1)) 2 = ⟨N - 1, by omega⟩ := cycSub_zero_two (by omega)
    have h_c1_0 : cycSub (⟨1, by omega⟩ : Fin (N + 1)) 0 = ⟨1, by omega⟩ :=
      cycSub_val_of_le ⟨1, by omega⟩ (Nat.zero_le _)
    have h_c1_1 : cycSub (⟨1, by omega⟩ : Fin (N + 1)) 1 = 0 := cycSub_one_one (by omega)
    have h_c1_2 : cycSub (⟨1, by omega⟩ : Fin (N + 1)) 2 = ⟨N, by omega⟩ :=
      cycSub_one_two (by omega)
    have hL : IsBaseTriple M (a' 0 0) (a' ⟨N, by omega⟩ 1) (a' ⟨N - 1, by omega⟩ 2) := by
      have h := hw 0; rwa [h_c0_0, h_c0_1, h_c0_2] at h
    have hR : IsBaseTriple M (a' ⟨1, by omega⟩ 0) (a' 0 1) (a' ⟨N, by omega⟩ 2) := by
      have h := hw ⟨1, by omega⟩; rwa [h_c1_0, h_c1_1, h_c1_2] at h
    have hRowN : IsBaseTriple M (a' ⟨N, by omega⟩ 0) (a' ⟨N, by omega⟩ 1) (a' ⟨N, by omega⟩ 2) := by
      rw [← isBaseTriple_iff_fin3]
      have ⟨hinj, hbase⟩ := hA ⟨N, by omega⟩
      refine ⟨hinj.comp (π' ⟨N, by omega⟩).injective, ?_⟩
      have hset : Set.range (a' ⟨N, by omega⟩) = Set.range (A ⟨N, by omega⟩) := by
        ext t; simp only [a', Fin.castSucc_mk, Set.mem_range]
        exact ⟨fun ⟨s, hs⟩ => ⟨_, hs⟩, fun ⟨s, hs⟩ => ⟨(π' ⟨N, by omega⟩).symm s, by simpa using hs⟩⟩
      exact hset ▸ hbase
    have hRow0 : IsBaseTriple M (a' 0 0) (a' 0 1) (a' 0 2) := by
      rw [← isBaseTriple_iff_fin3]
      have ⟨hinj, hbase⟩ := hA 0
      refine ⟨hinj.comp (π' 0).injective, ?_⟩
      have hset : Set.range (a' 0) = Set.range (A 0) := by
        ext t; simp only [a', Fin.castSucc_zero, Set.mem_range]
        exact ⟨fun ⟨s, hs⟩ => ⟨_, hs⟩, fun ⟨s, hs⟩ => ⟨(π' 0).symm s, by simpa using hs⟩⟩
      exact hset ▸ hbase
    have hb_np : NonPar M (a' ⟨N, by omega⟩ 1) (a' ⟨N, by omega⟩ 2) :=
      nonPar_of_isBaseTriple (isBaseTriple_perm hRowN).2.2.1
    have hc_np : NonPar M (a' 0 0) (a' 0 1) := nonPar_of_isBaseTriple hRow0
    let D : Fin 3 → α := A (Fin.last (N + 1))
    have hD : IsBaseTriple M (D 0) (D 1) (D 2) :=
      (isBaseTriple_iff_fin3 D).mp (hA (Fin.last (N + 1)))
    obtain ⟨sb, sc, σ, hsp_last, hsp_zero, hsp_one⟩ :=
      rank3_2x2_splice D hb_np hc_np hL hR hD
    let π : Fin (N + 2) → Equiv.Perm (Fin 3) := fun i =>
      if i.1 = N + 1 then σ
      else if i.1 = N then (swap12 sb).trans (π' ⟨N, by omega⟩)
      else if i.1 = 0 then (swap01 sc).trans (π' 0)
      else if hi : i.1 < N + 1 then π' ⟨i.1, hi⟩
      else Equiv.refl (Fin 3)
    have hπ_last : π ⟨N + 1, by omega⟩ = σ := by
      dsimp [π]; rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    have hπ_N : π ⟨N, by omega⟩ = (swap12 sb).trans (π' ⟨N, by omega⟩) := by
      have h1 : ¬(N = N + 1) := by omega
      dsimp [π]
      rw [ite_eq_right_iff.mpr (fun h => (h1 h).elim),
          ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    have hπ_0 : π 0 = (swap01 sc).trans (π' 0) := by
      have h0v : (0 : Fin (N + 2)).1 = 0 := Nat.zero_mod _
      have h1 : ¬((0 : Fin (N + 2)).1 = N + 1) := by rw [h0v]; omega
      have h2 : ¬((0 : Fin (N + 2)).1 = N) := by rw [h0v]; omega
      dsimp only [π]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h0v]
    have hπ_mid : ∀ (k : ℕ) (hk0 : k ≠ 0) (hkN : k < N),
        π ⟨k, by omega⟩ = π' ⟨k, by omega⟩ := by
      intro k hk0 hkN
      have h1 : ¬(k = N + 1) := by omega
      have h2 : ¬(k = N) := by omega
      have h4 : k < N + 1 := by omega
      dsimp only [π]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hk0, dite_eq_left h4]
    have hsw12_0 : ∀ b : Bool, swap12 b 0 = 0 := by intro b; cases b <;> decide
    have hsw12_1t : swap12 true 1 = 2 := by decide
    have hsw12_1f : swap12 false 1 = 1 := by decide
    have hsw12_2t : swap12 true 2 = 1 := by decide
    have hsw12_2f : swap12 false 2 = 2 := by decide
    have hsw01_0t : swap01 true 0 = 1 := by decide
    have hsw01_0f : swap01 false 0 = 0 := by decide
    have hsw01_1t : swap01 true 1 = 0 := by decide
    have hsw01_1f : swap01 false 1 = 1 := by decide
    have hsw01_2 : ∀ b : Bool, swap01 b 2 = 2 := by intro b; cases b <;> decide
    refine ⟨π, fun j => ?_⟩
    rw [isBaseTriple_iff_fin3]
    change IsBaseTriple M
      (A (cycSub j 0) (π (cycSub j 0) 0))
      (A (cycSub j 1) (π (cycSub j 1) 1))
      (A (cycSub j 2) (π (cycSub j 2) 2))
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      rw [hj_eq]
      have hc0 : cycSub (0 : Fin (N + 2)) 0 = 0 := cycSub_zero_zero
      have hc1 : cycSub (0 : Fin (N + 2)) 1 = ⟨N + 1, by omega⟩ := cycSub_zero_one (by omega)
      have hc2 : cycSub (0 : Fin (N + 2)) 2 = ⟨N, by omega⟩ := cycSub_zero_two (by omega)
      rw [hc0, hc1, hc2, hπ_0, hπ_last, hπ_N]
      have hp0 : A 0 (((swap01 sc).trans (π' 0)) 0) = if sc then a' 0 1 else a' 0 0 := by
        cases sc <;> simp [a', Equiv.trans_apply, hsw01_0t, hsw01_0f]
      have hp1 : A ⟨N + 1, by omega⟩ (σ 1) = D (σ 1) := rfl
      have hp2 : A ⟨N, by omega⟩ (((swap12 sb).trans (π' ⟨N, by omega⟩)) 2) =
          if sb then a' ⟨N, by omega⟩ 1 else a' ⟨N, by omega⟩ 2 := by
        cases sb <;> simp [ha'_def, Equiv.trans_apply, hsw12_2t, hsw12_2f]
      rw [hp0, hp1, hp2]
      exact hsp_zero
    · by_cases hj1 : j.1 = 1
      · let j1 : Fin (N + 2) := ⟨1, by omega⟩
        have hj_eq : j = j1 := Fin.ext hj1
        rw [hj_eq]
        have hc0 : cycSub j1 0 = j1 := cycSub_val_of_le j1 (Nat.zero_le _)
        have hc1 : cycSub j1 1 = 0 := cycSub_one_one (by omega)
        have hc2 : cycSub j1 2 = ⟨N + 1, by omega⟩ := cycSub_one_two (by omega)
        rw [hc0, hc1, hc2, hπ_0, hπ_last]
        have hp0 : A j1 (π j1 0) = a' ⟨1, by omega⟩ 0 := by
          change A ⟨1, by omega⟩ (π ⟨1, by omega⟩ 0) = a' ⟨1, by omega⟩ 0
          rw [hπ_mid 1 (by omega) (by omega), ha'_def]
        have hp1 : A 0 (((swap01 sc).trans (π' 0)) 1) = if sc then a' 0 0 else a' 0 1 := by
          cases sc <;> simp [a', Equiv.trans_apply, hsw01_1t, hsw01_1f]
        have hp2 : A ⟨N + 1, by omega⟩ (σ 2) = D (σ 2) := rfl
        rw [hp0, hp1, hp2]
        exact hsp_one
      · by_cases hj_last : j.1 = N + 1
        · let jl : Fin (N + 2) := ⟨N + 1, by omega⟩
          have hj_eq : j = jl := Fin.ext hj_last
          rw [hj_eq]
          have hc0 : cycSub jl 0 = jl := cycSub_val_of_le jl (Nat.zero_le _)
          have hc1 : cycSub jl 1 = ⟨N, by omega⟩ := cycSub_val_of_le jl (by dsimp [jl]; omega)
          have hc2 : cycSub jl 2 = ⟨N - 1, by omega⟩ := cycSub_val_of_le jl (by dsimp [jl]; omega)
          rw [hc0, hc1, hc2, show jl = ⟨N + 1, by omega⟩ from rfl, hπ_last, hπ_N]
          have hp0 : A ⟨N + 1, by omega⟩ (σ 0) = D (σ 0) := rfl
          have hp1 : A ⟨N, by omega⟩ (((swap12 sb).trans (π' ⟨N, by omega⟩)) 1) =
              if sb then a' ⟨N, by omega⟩ 2 else a' ⟨N, by omega⟩ 1 := by
            cases sb <;> simp [ha'_def, Equiv.trans_apply, hsw12_1t, hsw12_1f]
          have hp2 : A ⟨N - 1, by omega⟩ (π ⟨N - 1, by omega⟩ 2) = a' ⟨N - 1, by omega⟩ 2 := by
            rw [hπ_mid (N - 1) (by omega) (by omega), ha'_def]
          rw [hp0, hp1, hp2]
          exact hsp_last
        · have hj_ge2 : 2 ≤ j.1 := by omega
          have hj_leN : j.1 ≤ N := by omega
          let j' : Fin (N + 1) := ⟨j.1, by omega⟩
          have hc0 : cycSub j 0 = ⟨j.1, by omega⟩ := cycSub_val_of_le j (Nat.zero_le _)
          have hc1 : cycSub j 1 = ⟨j.1 - 1, by omega⟩ := cycSub_val_of_le j (by omega)
          have hc2 : cycSub j 2 = ⟨j.1 - 2, by omega⟩ := cycSub_val_of_le j (by omega)
          have hc0' : cycSub j' 0 = ⟨j.1, by omega⟩ := cycSub_val_of_le j' (Nat.zero_le _)
          have hc1' : cycSub j' 1 = ⟨j.1 - 1, by omega⟩ := cycSub_val_of_le j' (by dsimp [j']; omega)
          have hc2' : cycSub j' 2 = ⟨j.1 - 2, by omega⟩ := cycSub_val_of_le j' (by dsimp [j']; omega)
          rw [hc0, hc1, hc2]
          have hmid := hw j'
          rw [hc0', hc1', hc2'] at hmid
          have heq0 : A ⟨j.1, by omega⟩ (π ⟨j.1, by omega⟩ 0) = a' ⟨j.1, by omega⟩ 0 := by
            by_cases hJN : j.1 = N
            · have hf1 : (⟨j.1, by omega⟩ : Fin (N + 2)) = ⟨N, by omega⟩ := Fin.ext hJN
              have hf2 : (⟨j.1, by omega⟩ : Fin (N + 1)) = ⟨N, by omega⟩ := Fin.ext hJN
              rw [hf1, hf2, hπ_N, ha'_def, Equiv.trans_apply, hsw12_0]
            · rw [hπ_mid j.1 (by omega) (by omega), ha'_def]
          have heq1 : A ⟨j.1 - 1, by omega⟩ (π ⟨j.1 - 1, by omega⟩ 1) = a' ⟨j.1 - 1, by omega⟩ 1 := by
            rw [hπ_mid (j.1 - 1) (by omega) (by omega), ha'_def]
          have heq2 : A ⟨j.1 - 2, by omega⟩ (π ⟨j.1 - 2, by omega⟩ 2) = a' ⟨j.1 - 2, by omega⟩ 2 := by
            by_cases hJ2 : j.1 - 2 = 0
            · have hf1 : (⟨j.1 - 2, by omega⟩ : Fin (N + 2)) = 0 := by
                ext; change j.1 - 2 = 0 % (N + 2); simpa using hJ2
              have hf2 : (⟨j.1 - 2, by omega⟩ : Fin (N + 1)) = 0 := by
                ext; change j.1 - 2 = 0 % (N + 1); simpa using hJ2
              rw [hf1, hf2, hπ_0, Equiv.trans_apply, hsw01_2]; rfl
            · rw [hπ_mid (j.1 - 2) hJ2 (by omega), ha'_def]
          rw [heq0, heq1, heq2]
          exact hmid

end TruthMines.Results.RotasBasisConjecture
