module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Function

/-!
# Census advice in the nondeterministic query model

The only known unconditional link between `NEXP` and `coNEXP` is the census argument:
`coNEXP ⊆ NEXP/(n+1)`, the advice being the number of members of the `NEXP` language at the given
length.  This file isolates the query-model core of that argument and shows that its advice cannot
be reduced by any argument that treats the verifier as a black box.

There are finitely many inputs `x : X`; each oracle position `p : P` lies in the block `blk p`.
An advised nondeterministic query algorithm assigns to each advice value and input a set of
certificates, each a finite set of positions answered "yes" and a finite set answered "no".  The
task is to accept exactly the inputs whose block contains no oracle position.

* `census_works`: `card X + 1` advice values suffice, with no "no" answers at all.
* `exists_oracle_defeating_advice`: with at most `card X` advice values, any algorithm whose
  certificates have at most `q` "no" answers is defeated by some finite oracle, as soon as every
  block has more than `q * card Adv` positions.  The number of "yes" answers is unrestricted.

This is a relativization obstruction for one proof route.  It says nothing about `NEXP` versus
`coNEXP` themselves.
-/

@[expose] public section

namespace TruthMines.NexpVsCoNexp

/-- One accepting path of a nondeterministic query computation: the positions it found in the
oracle and the positions it found outside it. -/
structure Cert (P : Type*) where
  /-- positions answered "yes" -/
  yes : Finset P
  /-- positions answered "no" -/
  no : Finset P

variable {X P Adv : Type*}

/-- The oracle `A` answers the queries of `c` as recorded. -/
def Cert.Holds (c : Cert P) (A : Set P) : Prop :=
  (∀ p ∈ c.yes, p ∈ A) ∧ ∀ p ∈ c.no, p ∉ A

/-- The algorithm `M` accepts `x` with advice `α` on oracle `A`. -/
def Accepts (M : Adv → X → Set (Cert P)) (α : Adv) (x : X) (A : Set P) : Prop :=
  ∃ c ∈ M α x, c.Holds A

/-- The block of `x` contains no position of `A`. -/
def EmptyBlock (blk : P → X) (A : Set P) (x : X) : Prop :=
  ∀ p ∈ A, blk p ≠ x

/-- With advice `α` the algorithm accepts exactly the inputs with empty block. -/
def Works (blk : P → X) (M : Adv → X → Set (Cert P)) (α : Adv) (A : Set P) : Prop :=
  ∀ x, Accepts M α x A ↔ EmptyBlock blk A x

/-- The census algorithm: with advice `c`, accept `x` on exhibiting `c` oracle positions in
distinct blocks other than the block of `x`. -/
def censusAlgo [Fintype X] (blk : P → X) : Fin (Fintype.card X + 1) → X → Set (Cert P) :=
  fun c x => {cert | cert.no = ∅ ∧ cert.yes.card = (c : ℕ) ∧
    Set.InjOn blk (cert.yes : Set P) ∧ ∀ p ∈ cert.yes, blk p ≠ x}

/-- The census algorithm never uses a "no" answer. -/
theorem censusAlgo_no [Fintype X] (blk : P → X) (c : Fin (Fintype.card X + 1)) (x : X)
    (cert : Cert P) (h : cert ∈ censusAlgo blk c x) : cert.no = ∅ := h.1

/-- The census algorithm asks at most `card X` questions on an accepting path. -/
theorem censusAlgo_yes_card [Fintype X] (blk : P → X) (c : Fin (Fintype.card X + 1)) (x : X)
    (cert : Cert P) (h : cert ∈ censusAlgo blk c x) : cert.yes.card ≤ Fintype.card X := by
  rw [h.2.1]
  exact Nat.lt_succ_iff.mp c.isLt

/-- **Census upper bound.**  For every oracle the number of nonempty blocks is a correct advice
value. -/
theorem census_works [Fintype X] (blk : P → X) (A : Set P) :
    ∃ c, Works blk (censusAlgo blk) c A := by
  classical
  let N : Finset X := Finset.univ.filter fun x => ∃ p ∈ A, blk p = x
  have hN : ∀ x, x ∈ N ↔ ∃ p ∈ A, blk p = x := fun x => by simp [N]
  have hNcard : N.card < Fintype.card X + 1 := Nat.lt_succ_iff.mpr (Finset.card_le_univ N)
  refine ⟨⟨N.card, hNcard⟩, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨cert, ⟨-, hcard, hinj, hne⟩, hyes, -⟩
    intro p hpA hpx
    have hsub : cert.yes.image blk ⊆ N.erase x := by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨hne r hr, (hN _).mpr ⟨r, hyes r hr, rfl⟩⟩
    have himg : (cert.yes.image blk).card = N.card := by
      rw [Finset.card_image_of_injOn hinj]
      exact hcard
    have hxN : x ∈ N := (hN x).mpr ⟨p, hpA, hpx⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_lt_of_mem hxN
    omega
  · intro hempty
    choose g hgA hgblk using fun y : N => (hN y.1).mp y.2
    have hginj : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      rw [← hgblk a, ← hgblk b, hab]
    refine ⟨⟨Finset.univ.image g, ∅⟩, ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hginj]
      simp
    · intro r hr s hs hrs
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      rw [hgblk a, hgblk b] at hrs
      rw [Subtype.ext hrs]
    · intro r hr
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hr
      exact hempty _ (hgA a)
    · intro r hr
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hr
      exact hgA a
    · intro r hr
      simp at hr

/-- **Census lower bound.**  Let every certificate have at most `q` "no" answers and let every
block keep a position outside any set of `q * card Adv` positions.  If there are at most `card X`
advice values, then some finite oracle makes every advice value fail. -/
theorem exists_oracle_defeating_advice [Fintype X] [Fintype Adv] [DecidableEq P]
    (blk : P → X) (M : Adv → X → Set (Cert P)) (q : ℕ)
    (hq : ∀ α x, ∀ c ∈ M α x, c.no.card ≤ q)
    (hbig : ∀ (x : X) (F : Finset P), F.card ≤ q * Fintype.card Adv → ∃ p, p ∉ F ∧ blk p = x)
    (hadv : Fintype.card Adv ≤ Fintype.card X) :
    ∃ A : Finset P, ∀ α, ¬ Works blk M α (A : Set P) := by
  classical
  by_contra hcon
  have hcon' : ∀ A : Finset P, ∃ α, Works blk M α (A : Set P) := by
    intro A
    by_contra h
    exact hcon ⟨A, fun α hα => h ⟨α, hα⟩⟩
  -- An advice value is dead on `(A, F)` when it accepts an input with nonempty block through a
  -- certificate whose "no" answers all lie in the protected set `F`.
  have dead : ∀ (A F : Finset P) (α : Adv), (∀ p ∈ F, p ∉ A) →
      (∃ x, (∃ p ∈ A, blk p = x) ∧ ∃ c ∈ M α x, (∀ p ∈ c.yes, p ∈ A) ∧ ∀ p ∈ c.no, p ∈ F) →
      ¬ Works blk M α (A : Set P) := by
    rintro A F α hFA ⟨x, ⟨p, hpA, hpx⟩, c, hc, hyes, hno⟩ hW
    have hacc : Accepts M α x (A : Set P) :=
      ⟨c, hc, fun r hr => Finset.mem_coe.mpr (hyes r hr),
        fun r hr hrA => hFA r (hno r hr) (Finset.mem_coe.mp hrA)⟩
    exact (hW x).mp hacc p (Finset.mem_coe.mpr hpA) hpx
  have key : ∀ j, j ≤ Fintype.card Adv → ∃ (A F : Finset P) (G : Finset Adv) (S : Finset X),
      G.card = j ∧ S.card ≤ j ∧ (∀ p ∈ A, blk p ∈ S) ∧ F.card ≤ q * j ∧ (∀ p ∈ F, p ∉ A) ∧
      ∀ α ∈ G, ∃ x, (∃ p ∈ A, blk p = x) ∧
        ∃ c ∈ M α x, (∀ p ∈ c.yes, p ∈ A) ∧ ∀ p ∈ c.no, p ∈ F := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨∅, ∅, ∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨A, F, G, S, hG, hS, hAS, hF, hFA, hK⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨α₀, hα₀⟩ := hcon' A
      have hα₀G : α₀ ∉ G := fun hmem => dead A F α₀ hFA (hK α₀ hmem) hα₀
      have hSlt : S.card < Fintype.card X :=
        lt_of_le_of_lt hS (lt_of_lt_of_le (Nat.lt_of_succ_le hj) hadv)
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ S := by
        by_contra h
        have hall : ∀ x, x ∈ S := fun x => by
          by_contra hx
          exact h ⟨x, hx⟩
        rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hSlt
        exact lt_irrefl _ hSlt
      have hempty : EmptyBlock blk (A : Set P) x₀ := fun p hp hpx =>
        hx₀ (hpx ▸ hAS p (Finset.mem_coe.mp hp))
      obtain ⟨c, hc, hyes, hno⟩ := (hα₀ x₀).mpr hempty
      have hF' : (F ∪ c.no).card ≤ q * (j + 1) := by
        have h1 := Finset.card_union_le F c.no
        have h2 := hq α₀ x₀ c hc
        rw [Nat.mul_succ]
        omega
      obtain ⟨z, hzF, hzx⟩ := hbig x₀ (F ∪ c.no) (le_trans hF' (Nat.mul_le_mul_left q hj))
      refine ⟨insert z A, F ∪ c.no, insert α₀ G, insert x₀ S, ?_, ?_, ?_, hF', ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hα₀G, hG]
      · exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ hS)
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · rw [hzx]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hAS p hp)
      · intro p hp hpA
        rcases Finset.mem_insert.mp hpA with rfl | hpA
        · exact hzF hp
        · rcases Finset.mem_union.mp hp with hp | hp
          · exact hFA p hp hpA
          · exact hno p hp (Finset.mem_coe.mpr hpA)
      · intro α hα
        rcases Finset.mem_insert.mp hα with rfl | hα
        · exact ⟨x₀, ⟨z, Finset.mem_insert_self _ _, hzx⟩, c, hc,
            fun p hp => Finset.mem_insert_of_mem (Finset.mem_coe.mp (hyes p hp)),
            fun p hp => Finset.mem_union_right _ hp⟩
        · obtain ⟨x, ⟨p, hpA, hpx⟩, c', hc', hyes', hno'⟩ := hK α hα
          exact ⟨x, ⟨p, Finset.mem_insert_of_mem hpA, hpx⟩, c', hc',
            fun r hr => Finset.mem_insert_of_mem (hyes' r hr),
            fun r hr => Finset.mem_union_left _ (hno' r hr)⟩
  obtain ⟨A, F, G, S, hG, -, -, -, hFA, hK⟩ := key _ le_rfl
  obtain ⟨α, hα⟩ := hcon' A
  have hGuniv : G = Finset.univ := Finset.eq_univ_of_card G hG
  exact dead A F α hFA (hK α (hGuniv ▸ Finset.mem_univ α)) hα

/-- **Exact advice count** on blocks `{x} × ℕ`.  The census algorithm succeeds with `card X + 1`
advice values and no "no" answers; with `card X` advice values or fewer, every algorithm with a
bound on the "no" answers of its certificates fails on some finite oracle. -/
theorem census_advice_exact [Fintype X] :
    (∃ M : Fin (Fintype.card X + 1) → X → Set (Cert (X × ℕ)),
      (∀ α x, ∀ c ∈ M α x, c.no = ∅ ∧ c.yes.card ≤ Fintype.card X) ∧
        ∀ A : Set (X × ℕ), ∃ α, Works Prod.fst M α A) ∧
    ∀ (Adv : Type) [Fintype Adv], Fintype.card Adv ≤ Fintype.card X →
      ∀ (M : Adv → X → Set (Cert (X × ℕ))) (q : ℕ), (∀ α x, ∀ c ∈ M α x, c.no.card ≤ q) →
        ∃ A : Finset (X × ℕ), ∀ α, ¬ Works Prod.fst M α (A : Set (X × ℕ)) := by
  classical
  refine ⟨⟨censusAlgo Prod.fst, fun α x c hc =>
    ⟨censusAlgo_no _ α x c hc, censusAlgo_yes_card _ α x c hc⟩, census_works Prod.fst⟩, ?_⟩
  intro Adv _ hadv M q hq
  refine exists_oracle_defeating_advice Prod.fst M q hq ?_ hadv
  intro x F _
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (F.image Prod.snd)
  exact ⟨(x, n), fun h => hn (Finset.mem_image.mpr ⟨(x, n), h, rfl⟩), rfl⟩

end TruthMines.NexpVsCoNexp
