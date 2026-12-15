import TruthMines.SubcubicSynchronization.Neighbors

/-!
# Choosing nested time intervals

The index increases as the time budget decreases. We need many intervals
with small corank variation, each with its own tolerance, and a single
short image usable for all of them. A fixed sequence of disjoint intervals
need not work, since the tolerances could be summable. We choose a nested
sequence instead.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

/-- If the variation bounds alternate with intervals of different lengths,
we can still select a calm interval in a bounded number of steps. -/
private lemma interval {k n : ℕ} (hk : 0 < k) {d : ℕ → ℕ} (hd : ∀ i, d i ≤ n)
    (b : ℕ → ℕ) :
    ∃ r < k, k * (d (b r) - d (b (r+1))) ≤ n := by
  by_contra! h
  have hh (r : ℕ) (hr : r ≤ k) :
      k * d (b r) + r * (n + 1) ≤ k * d (b 0) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hi := ih (by omega)
      have := h r hr
      rw [Nat.mul_sub] at this
      rw [Nat.succ_mul]
      omega
  have := hh k le_rfl
  have := Nat.mul_le_mul_left k (hd (b 0))
  rw [Nat.mul_add, Nat.mul_one] at *
  omega

/-- The selected leaf `l` may depend on the sequence `d`. The bound `B`
on all the indices is uniform in `d` and `n`. -/
private lemma nested (q : ℕ → ℕ) (hq : ∀ i, 0 < q i) (depth i : ℕ) :
    ∃ B > i, ∀ {n r : ℕ} (d : ℕ → ℕ) (p : ℕ → ℕ → ℕ), (∀ j, d j ≤ n) → Antitone d →
      (∀ a b l, i ≤ a → a < b → b < l → l ≤ B → q a * (d b - d l) ≤ n →
        p l b + r ≤ p l a) →
      ∃ l, i < l ∧ l ≤ B ∧ depth*r ≤ p l i := by
  induction depth generalizing i with
  | zero =>
    refine ⟨i+1,by omega,?_⟩
    intro n r d p _ _ _
    exact ⟨i+1,by omega,le_rfl,by simp⟩
  | succ depth ih =>
    choose C hC hstep using ih
    let b : ℕ → ℕ := fun x => C^[x] (i+1)
    have hnext (x : ℕ) : b (x+1) = C (b x) := Function.iterate_succ_apply' _ _ _
    have hb : StrictMono b := strictMono_nat_of_lt_succ fun x => by
      rw [hnext]
      exact hC _
    have hi (x : ℕ) : i < b x := lt_of_lt_of_le (Nat.lt_succ_self i) (hb.monotone (Nat.zero_le x))
    refine ⟨b (q i),hi _,?_⟩
    intro n r d p hd ham hinc
    obtain ⟨x,hx,hsmall⟩ := interval (hq i) hd b
    have hbound : C (b x) ≤ b (q i) := (hnext x).symm.le.trans (hb.monotone hx)
    obtain ⟨l,hl,hl',hlp⟩ := hstep (b x) d p hd ham
      (fun a c l ha hac hcl hl => hinc a c l ((hi x).le.trans ha) hac hcl (hl.trans hbound))
    have hvar : q i * (d (b x) - d l) ≤ n := by
      rw [hnext] at hsmall
      exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (ham hl') _)).trans hsmall
    refine ⟨l,(hi x).trans hl,hl'.trans hbound,?_⟩
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right hlp _).trans (hinc i (b x) l le_rfl (hi x) hl
      (hl'.trans hbound) hvar)

private lemma enough_growth {n k f s x M d q : ℕ} (hq : q = 4*k*f)
    (hs : n ≤ k*s) (he : q*d ≤ 2*n) (hm : n < f*M) (h : s*M ≤ x*M + n*d) :
    s ≤ 2*x := by
  have hdk : 2*k*d < M := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2*f) ?_
    calc
      _ = q*d := by rw [hq]; ring
      _ ≤ 2*n := he
      _ < 2*(f*M) := by omega
      _ = _ := by ring
  have hnd : 2*(n*d) ≤ s*M := by
    calc
      _ ≤ 2*(k*s*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d hs)
      _ = s*(2*k*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left s hdk.le
  apply le_of_mul_le_mul_right _ (show 0 < M by omega)
  rw [Nat.mul_assoc]
  omega

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

/-- Increase the time from `a` to `2t`. A large degree already at time `t`
forces the addition of at least half the size of `S` to the fringe. -/
private lemma fringe_growth {v : List α} {a e t k f q : ℕ} {S : Finset Q}
    (hc : A.IsStronglyConnected) (hq : q = 4*k*f) (hq' : 0 < q)
    (hv : v.length ≤ a) (hn : Fintype.card Q ≤ a) (ht : q*(3*a) ≤ t)
    (hr : Returns A v (a + Fintype.card Q) e) (he : q*e ≤ Fintype.card Q)
    (hsub : S ⊆ A.image univ v) (hs : A.IsMergeIndependent (2*t) S)
    (hsize : Fintype.card Q ≤ k * #S)
    (hm : Fintype.card Q < f * topDegree A (A.image univ v) t) :
    let R := A.image univ v
    2 * #(fringe A R S a) + #S ≤ 2 * #(fringe A R S (2*t)) := by
  let R := A.image univ v
  let n := Fintype.card Q
  have hdeg (x : ℕ) : topDegree A R x ≤ n := (topDegree_le _ _ _).trans (card_le_univ _)
  obtain ⟨i,hi,h⟩ := exists_calm_step
    (seq := topDegree A R) (fun _ => topDegree_mono _ _ (Nat.le_succ _)) hdeg hq' t (3*a)
  let c := t + i*(3*a)
  let b := t + (i+1)*(3*a)
  have hc' : c + a + Fintype.card Q + v.length ≤ b := by
    unfold c b
    rw [Nat.succ_mul i (3*a)]
    omega
  have hb : b ≤ 2*t := by
    have : (i+1)*(3*a) ≤ t := (Nat.mul_le_mul_right (3*a) hi).trans ht
    unfold b
    omega
  have hab : a ≤ b := by omega
  have hvar : q*(topDegree A R b - topDegree A R c + e) ≤ 2*n := by
    rw [Nat.mul_add]
    have := (Nat.mul_le_mul_left q h).trans (Nat.mul_div_le n q)
    unfold c b n at *
    omega
  have hmax := hm.trans_le (Nat.mul_le_mul_left f
    (topDegree_mono A R (by unfold b; omega : t ≤ b)))
  have hex := hr.expansion hc hc' hsub (A.isMergeIndependent_mono hb hs)
  have hg : #S ≤ 2 * #(fringe A R S b \ fringe A R S a) :=
    enough_growth hq hsize hvar hmax (hex.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_univ R)) _))
  have := card_sdiff_add_card_eq_card (fringe_mono (A := A) (R := R) (S := S) hab)
  have := card_le_card (fringe_mono (A := A) (R := R) (S := S) hb)
  dsimp only
  unfold R at *
  omega

/-- A large independent set at the longest time forces a sparse graph
at one of a bounded list of shorter times. At that time the degree bound
is as small as prescribed by `f`, relative to the number of states. -/
private lemma sparse_sequence (k : ℕ) (hk : 0 < k) (f : ℕ → ℕ) (hf : ∀ i, 0 < f i) :
    ∃ B > 0, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α) (t : ℕ → ℕ) (S : Finset Q),
      A.IsStronglyConnected → A.IsSynchronizing →
      (∀ i j, i < j → 24*k*f i*t j ≤ t i) → Fintype.card Q ≤ t B →
      Fintype.card Q ≤ k * #S → A.IsMergeIndependent (10*t 0) S →
      ∃ i j, i < j ∧ j ≤ B ∧ ∃ (v : List α) (e : ℕ), v.length ≤ t j ∧
        Returns A v (2*t j + Fintype.card Q) e ∧ f i * e ≤ Fintype.card Q ∧
        f i * topDegree A (A.image univ v) (t i) ≤ Fintype.card Q := by
  let q := fun i => 4*k*f i
  have hq (i : ℕ) : 0 < q i := by
    have := hf i
    unfold q
    positivity
  obtain ⟨B,hB,hsel⟩ := nested q hq (2*k+1) 0
  refine ⟨B,hB,?_⟩
  intro Q α _ _ _ A t S hc hs hsep hn hsize hind
  let n := Fintype.card Q
  have hshrink {i j : ℕ} (h : i < j) : 8*t j ≤ t i := by
    have hmul := Nat.mul_le_mul hk (hf i)
    refine le_trans (Nat.mul_le_mul_right _ ?_) (hsep i j h)
    rw [Nat.mul_assoc]
    omega
  have hanti : Antitone t := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    have := hshrink h
    omega
  let d := fun j => A.maxCorankAtLength (8*t j)
  have hd (j : ℕ) : d j ≤ n := (A.maxCorankAtLength_lt_card _).le
  have ham : Antitone d := fun _ _ h =>
    A.maxCorankAtLength_mono (Nat.mul_le_mul_left _ (hanti h))
  choose v hv _ hcard using fun l => A.exists_word_maxCorankAtLength hs (8*t l)
  let R := fun l => A.image univ (v l)
  let X := fun l => A.image S (v l)
  let p := fun l i => 2 * #(fringe A (R l) (X l) (2*t i))
  by_contra hno
  have hg (i j l : ℕ) (_hi : 0 ≤ i) (hij : i < j) (hjl : j < l) (hl : l ≤ B)
      (he : q i * (d j - d l) ≤ n) : p l j + #S ≤ p l i := by
    have hv' := (hv l).trans (hshrink hjl)
    have hn' := hn.trans (hanti (hjl.le.trans hl))
    have hr : Returns A (v l) (2*t j + n) (d j - d l) := by
      intro u hu
      have hw : (v l ++ u ++ v l).length ≤ 8*t j := by
        simp only [List.length_append]
        unfold n at *
        omega
      have h := A.corank_le_maxCorankAtLength hw
      change n - rank A (v l ++ u ++ v l) ≤ d j at h
      have hvl : rank A (v l) + d l = n := hcard l
      omega
    have hfq : f i ≤ q i := Nat.le_mul_of_pos_left _ (by omega)
    have hm : n < f i * topDegree A (R l) (t i) := by
      by_contra! hle
      exact hno ⟨i,j,hij,hjl.le.trans hl,v l,_,hv',hr,
        (Nat.mul_le_mul_right _ hfq).trans he,hle⟩
    have hi0 := hanti (Nat.zero_le i)
    have hl0 := hanti (Nat.zero_le l)
    obtain ⟨hxs,hxi⟩ := independent_image hind (v l)
      (by have := hv l; omega : 2*t i + (v l).length ≤ 10*t 0)
    have hxt : X l ⊆ R l := A.image_subset_image (subset_univ _) _
    have ht : q i * (3*(2*t j)) ≤ t i := by
      rw [show q i * (3*(2*t j)) = 24*k*f i*t j by unfold q; ring]
      exact hsep i j hij
    have hg' := fringe_growth hc rfl (hq i) (hv'.trans (by omega)) (hn'.trans (by omega))
      ht hr he hxt hxi (hxs.symm ▸ hsize) hm
    rw [← hxs]
    exact hg'
  obtain ⟨l,_,_,hp⟩ := hsel d p hd ham hg
  have hub : p l 0 ≤ 2*n := Nat.mul_le_mul_left _ (card_le_univ _)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hp
  have hnpos : 0 < Fintype.card Q := Fintype.card_pos
  have hsp : 0 < #S := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hsize
    omega
  unfold n at *
  omega

/-- Let `S` have at least a `1/k` fraction of the states and resist
compression for `L` steps. For an arbitrarily prescribed accuracy function
`f` there are a time `L/c` and a short image `R` such that even in every
`R u` for `|u| ≤ L/c` the maximum degree at time `L/c` is at most `n/f(c)`.
The index `c` is bounded independently of the automaton and of `L`.
There is also a uniform, possibly shorter time for nearly full returns. -/
theorem sparse_images (k : ℕ) (hk : 0 < k) (f : ℕ → ℕ) (hf : ∀ i, 0 < f i) :
    ∃ B > 0, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α) (L : ℕ) (S : Finset Q),
      A.IsStronglyConnected → A.IsSynchronizing →
      B * Fintype.card Q ≤ L → Fintype.card Q ≤ k * #S → A.IsMergeIndependent L S →
      ∃ c, 0 < c ∧ c ≤ B ∧ ∃ (v : List α) (e : ℕ), v.length ≤ L / c ∧
        Returns A v (L / B) e ∧ f c * e ≤ Fintype.card Q ∧
        ∀ u : List α, u.length ≤ L / c →
          f c * topDegree A (A.image (A.image univ v) u) (L / c) ≤ Fintype.card Q := by
  let D : ℕ → ℕ := Nat.rec 10 (fun _ x => 24*k*f (2*x)*x)
  have hD (i : ℕ) : D (i+1) = 24*k*f (2*D i)*D i := rfl
  have hm : Monotone D := monotone_nat_of_le_succ fun i => by
    rw [hD]
    have := hf (2*D i)
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hd (i : ℕ) : 0 < D i := (by decide : 0 < 10).trans_le (hm (Nat.zero_le i))
  obtain ⟨B,hB,h⟩ := sparse_sequence k hk (fun i => f (2*D i)) (fun _ => hf _)
  refine ⟨2*D B,by have := hd B; omega,?_⟩
  intro Q α _ _ _ A L S hc hs hL hsize hind
  let t (i : ℕ) := L / D i
  have ht (i j : ℕ) (hij : i < j) : 24*k*f (2*D i)*t j ≤ t i := by
    apply (Nat.le_div_iff_mul_le (hd i)).mpr
    calc
      _ = D (i+1) * t j := by rw [hD]; ring
      _ ≤ D j * t j := Nat.mul_le_mul_right _ (hm hij)
      _ ≤ _ := Nat.mul_div_le _ _
  have hn : Fintype.card Q ≤ t B := by
    rw [show t B = L / D B from rfl, Nat.le_div_iff_mul_le (hd B), Nat.mul_comm]
    rw [Nat.mul_assoc] at hL
    omega
  have h0 : 10*t 0 ≤ L := Nat.mul_div_le L 10
  obtain ⟨i,j,hij,hjb,v,e,hv,hr,he,hdeg⟩ := h A t S hc hs ht hn hsize
    (A.isMergeIndependent_mono h0 hind)
  have hi : L / (2*D i) = t i / 2 := by rw [Nat.mul_comm,← Nat.div_div_eq_div_mul]
  have hj : 2*t j ≤ t i := by
    have := hf (2*D i)
    have hmul := Nat.mul_le_mul hk this
    refine le_trans (Nat.mul_le_mul_right _ ?_) (ht i j hij)
    rw [Nat.mul_assoc]
    omega
  refine ⟨2*D i,by have := hd i; omega,Nat.mul_le_mul_left _ (hm (hij.le.trans hjb)),
    v,e,?_,?_,he,?_⟩
  · rw [hi]
    omega
  · intro u hu
    have hle : L / (2*D B) ≤ t j :=
      Nat.div_le_div_left (by have := hm hjb; omega) (hd j)
    exact hr u (by omega)
  · intro u hu
    rw [hi] at hu ⊢
    exact (Nat.mul_le_mul_left _ (topDegree_image _ u (by omega : t i / 2 + u.length ≤ t i))).trans
      hdeg

end TruthMines.SubcubicSynchronization
