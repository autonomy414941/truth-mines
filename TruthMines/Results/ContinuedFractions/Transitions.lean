module

public import TruthMines.Results.ContinuedFractions.Runs
public import TruthMines.Core.Combinatorics.Words.RauzyMarking

/-!
# A finite table of continued-fraction transitions

Use the marks of the graph of length-m words. From a mark i, take the
first mark v at distance at least p, and let u be its predecessor. Group
these steps by the three marked words and the letter leaving u. In a
group, every step has the same gap from u to v. The distance from i
to u can vary. Moving the cuts p places to the right makes its excess
over the minimum into an initial power of a fixed matrix.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Core.Combinatorics.Words

variable {d : ℕ → ℤ} {b p H m K : ℕ}

/-- A reference word and a run from the same starting point. -/
structure Jump (d : ℕ → ℤ) (p H : ℕ) where
  start : ℕ
  length : ℕ
  lower : p ≤ length
  upper : length ≤ H*p
  run : Run d start p

def Jump.Covers (J : Jump d p H) (i j : ℕ) : Prop :=
  i ≤ j ∧ block d p i = block d p J.start ∧
  block d p j = block d p (J.start+J.length) ∧
  ∃ h, 2*h ≤ J.run.period.m ∧
    word d i (j-i) = J.run.period.B^h * word d J.start J.length

abbrev Tag (K b : ℕ) := Fin (K+2) × Fin (K+2) × Fin (K+2) × Fin (b+1)

structure Step (M : Marking d m K) (p : ℕ) where
  i : ℕ
  u : ℕ
  v : ℕ
  mark : M.mark i
  le : i ≤ u
  lt : u < i+p
  far : i+p ≤ v
  gap : M.Gap u v

namespace Step

variable {M : Marking d m K}

def tag (S : Step M p) (hd : Alphabet d b) : Tag K b :=
  (M.tag S.i, M.tag S.u, M.tag S.v, ⟨(d (S.u+m)).toNat, by have := hd (S.u+m); omega⟩)

private theorem data (hd : Alphabet d b) (hm : 6*p ≤ m) (hp : 2 ≤ p)
    (S R : Step M p) (ht : S.tag hd = R.tag hd) :
    block d m S.i = block d m R.i ∧ block d m S.u = block d m R.u ∧
    block d m S.v = block d m R.v ∧ S.v-S.u = R.v-R.u ∧
    block d (S.v-S.u) S.u = block d (S.v-S.u) R.u := by
  simp only [tag, Prod.mk.injEq, Fin.mk.injEq] at ht
  have he : d (S.u+m) = d (R.u+m) := by
    have := hd (S.u+m)
    have := hd (R.u+m)
    omega
  exact ⟨M.read S.mark R.mark ht.1, M.read S.gap.2.1 R.gap.2.1 ht.2.1,
    M.read S.gap.2.2.1 R.gap.2.2.1 ht.2.2.1,
    Marking.gap_word (by omega) S.gap R.gap ht.2.1 he⟩

private theorem factor (hd : Alphabet d b) (hm : 6*p ≤ m) (hp : 2 ≤ p)
    (S R : Step M p) (ht : S.tag hd = R.tag hd) (hl : R.u-R.i ≤ S.u-S.i) :
    block d p (S.i+p) = block d p (R.i+p) ∧
    block d p (S.v+p) = block d p (R.v+p) ∧
    ∃ k < p, Period d (R.i+p) (4*p) k ∧
      word d (S.i+p) (S.v-S.i) =
        word d (R.i+p) k * word d (R.i+p) (R.v-R.i) := by
  obtain ⟨h₁, h₂, h₃, he, hf⟩ := data hd hm hp S R ht
  have := S.le
  have := R.le
  have := S.lt
  have := R.lt
  have := S.far
  have := R.far
  let k := S.u-S.i-(R.u-R.i)
  have hk : k < p := by unfold k; omega
  have hs : S.i+p+k = S.u+(R.i+p-R.u) := by unfold k; omega
  have hl' : S.v-S.i = k+(R.v-R.i) := by unfold k; omega
  refine ⟨block_shift h₁ (by omega), block_shift h₃ (by omega), k, hk, ?_, ?_⟩
  · intro t ht
    have hu := congrFun h₂ ⟨R.i+p-R.u+t, by omega⟩
    have hi := congrFun h₁ ⟨p+(t+k), by omega⟩
    simp only [block] at hu hi
    rw [← show S.u+(R.i+p-R.u+t) = S.i+(p+(t+k)) by omega,
      show R.u+(R.i+p-R.u+t) = R.i+p+t by omega] at *
    simpa only [add_assoc] using hu.symm.trans hi
  · rw [hl', word_add, word_eq (block_shift h₁ (by omega : p+k ≤ m))]
    congr 1
    apply word_eq
    funext t
    change d (S.i+p+k+t.val) = d (R.i+p+t.val)
    by_cases h : R.i+p+t.val < R.v
    · have h' := congrFun hf ⟨R.i+p-R.u+t.val, by omega⟩
      simp only [block] at h'
      convert h' using 2 <;> omega
    · have h' := congrFun h₃ ⟨R.i+p+t.val-R.v, by omega⟩
      simp only [block] at h'
      convert h' using 2 <;> omega

private theorem tableEntry (hd : Alphabet d b) (hm : 6*p ≤ m) (hp : 2 ≤ p)
    (hw : words d m ≤ K*(3*p)) (D : Jump d p (3*K+2)) (t : Tag K b) :
    ∃ J : Jump d p (3*K+2), ∀ S : Step M p, S.tag hd = t → J.Covers (S.i+p) (S.v+p) := by
  classical
  by_cases hx : ∃ r, ∃ S : Step M p, S.tag hd = t ∧ S.u-S.i = r
  · obtain ⟨R, ht, hr⟩ := Nat.find_spec hx
    have hu := M.gap_bound hd.finite R.gap
    have := R.lt
    have := R.far
    have hl : R.v-R.i ≤ (3*K+2)*p := by
      rw [show (3*K+2)*p = K*(3*p)+2*p by ring]
      omega
    obtain ⟨P, hP⟩ := exists_run hd (R.i+p) hp
    refine ⟨⟨R.i+p, R.v-R.i, by omega, hl, P⟩, ?_⟩
    intro S hs
    have hmin : R.u-R.i ≤ S.u-S.i := hr.trans_le (Nat.find_min' hx ⟨S, hs, rfl⟩)
    obtain ⟨hi, hv, k, hk, hper, he⟩ := factor hd hm hp S R (hs.trans ht.symm) hmin
    obtain ⟨l, hl, hw⟩ := hP k hk hper
    have := S.far
    refine ⟨by omega, hi, ?_, l, hl, ?_⟩
    · change block d p (S.v+p) = block d p (R.i+p+(R.v-R.i))
      rw [show R.i+p+(R.v-R.i) = R.v+p by omega]
      exact hv
    · rw [show S.v+p-(S.i+p) = S.v-S.i by omega, he, hw]
  · exact ⟨D, fun S hs => (hx ⟨_, S, hs, rfl⟩).elim⟩

end Step

abbrev Labels (K b : ℕ) := Option (Tag K b)

/-- A finite table at a single scale. It works for the entire infinite expansion. -/
theorem exists_table (hd : Alphabet d b) (hp : 2 ≤ p)
    (hw : words d (4*(3*p)) ≤ K*(3*p)) :
    ∃ (J : Labels K b → Jump d p (3*K+2)) (a : ℕ → ℕ), a 0 = 0 ∧
      ∀ i, ∃ t, (J t).Covers (a i) (a (i+1)) := by
  classical
  obtain ⟨m, hm, _, hw', hK⟩ := few_branches hd.finite (by omega) hw
  obtain ⟨M, hM⟩ := marking hd.finite hK 0
  obtain ⟨P, _⟩ := exists_run hd 0 hp
  let D : Jump d p (3*K+2) := ⟨0, p, le_rfl, by rw [Nat.add_mul]; omega, P⟩
  choose T hT using Step.tableEntry (M := M) hd (by omega) hp hw' D
  let J : Labels K b → Jump d p (3*K+2) := fun t => t.elim D T
  let X := {i : ℕ // i = 0 ∨ ∃ j, M.mark j ∧ i = j+p}
  have recStep (i : X) : ∃ j : X, ∃ t, (J t).Covers i.val j.val := by
    obtain ⟨i, rfl|⟨r, hr, rfl⟩⟩ := i
    · refine ⟨⟨p, .inr ⟨0, hM, by omega⟩⟩, none, Nat.zero_le _, rfl, ?_, 0, by omega, ?_⟩
      · change block d p p = block d p (0+p)
        rw [zero_add]
      · simp [J, D]
    · obtain ⟨u, v, hu, hu', hv, hg⟩ := M.split hr (by omega : 0 < p)
      let S : Step M p := ⟨r, u, v, hr, hu, hu', hv, hg⟩
      exact ⟨⟨v+p, .inr ⟨v, hg.2.2.1, rfl⟩⟩, some (S.tag hd), hT _ S rfl⟩
  choose g hg using recStep
  let f : ℕ → X := Nat.rec ⟨0, .inl rfl⟩ (fun _ x => g x)
  exact ⟨J, fun i => (f i).val, rfl, fun i => hg (f i)⟩

end TruthMines.ContinuedFractions
