module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Results.PHPPseudoSolutions.Defs

/-!
# Constructive $\mathbb{Z}$-Octet Designs for $\neg\mathcal{PHP}$

Proves from first principles (without external Nullstellensatz or polynomial-calculus degree lower
bounds) that for every $d \ge 1$, every `NeZero p`, every finite pigeon type `P`, and every finite
hole type `H` with $2d \le |H| + 1$ ($|H| \ge 2d - 1$), there exists an explicit degree-$d$ design
$L$ for `negPHPSystemOn P H p`, together with explicit control over degree-1 evaluations.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PHPPseudoSolutions

open scoped BigOperators Classical

/-! ### Part 1: Non-dependent tuple insertion, marginals, and disjoint octets -/

/-- Non-dependent insertion of `h` at position `r : Fin (k + 1)` into `u : Fin k → α`. -/
def insAt {α : Type} {k : ℕ} (r : Fin (k + 1)) (h : α) (u : Fin k → α) : Fin (k + 1) → α :=
  @Fin.insertNth k (fun _ => α) r h u

/-- Removal of position `r : Fin (k + 1)` from `t : Fin (k + 1) → α`. -/
def remAt {α : Type} {k : ℕ} (r : Fin (k + 1)) (t : Fin (k + 1) → α) : Fin k → α :=
  fun i => t (r.succAbove i)

@[simp]
private lemma insAt_same {α : Type} {k : ℕ} (r : Fin (k + 1)) (h : α) (u : Fin k → α) :
    insAt r h u r = h :=
  @Fin.insertNth_apply_same k (fun _ => α) r h u

@[simp]
private lemma insAt_succAbove {α : Type} {k : ℕ} (r : Fin (k + 1)) (h : α) (u : Fin k → α)
    (i : Fin k) :
    insAt r h u (r.succAbove i) = u i :=
  @Fin.insertNth_apply_succAbove k (fun _ => α) r h u i

@[simp]
private lemma remAt_insAt {α : Type} {k : ℕ} (r : Fin (k + 1)) (h : α) (u : Fin k → α) :
    remAt r (insAt r h u) = u := by
  ext i
  simp [remAt]

private lemma eq_or_succAbove {k : ℕ} (r i : Fin (k + 1)) :
    i = r ∨ ∃ j : Fin k, i = r.succAbove j := by
  by_cases h : i = r
  · exact Or.inl h
  · rcases Fin.exists_succAbove_eq h with ⟨j, hj⟩
    exact Or.inr ⟨j, hj.symm⟩

private lemma insAt_remAt {α : Type} {k : ℕ} (r : Fin (k + 1)) (t : Fin (k + 1) → α) {p : α}
    (hp : t r = p) :
    insAt r p (remAt r t) = t := by
  ext i
  rcases eq_or_succAbove r i with rfl | ⟨j, rfl⟩
  · simp [hp]
  · simp [remAt]

private lemma succAbove_val {k : ℕ} (r : Fin (k + 1)) (j : Fin k) :
    (r.succAbove j).1 = if j.1 < r.1 then j.1 else j.1 + 1 := by
  split_ifs with h
  · have hc : j.castSucc < r := h
    rw [Fin.succAbove_of_castSucc_lt r j hc]
    rfl
  · have hc : r ≤ j.castSucc := Nat.le_of_not_lt h
    rw [Fin.succAbove_of_le_castSucc r j hc]
    rfl

private lemma insAt_val {α : Type} {k : ℕ} (r : Fin (k + 1)) (h : α) (u : Fin k → α)
    (i : Fin (k + 1)) :
    insAt r h u i =
      if hi : i.1 < r.1 then u ⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ r.2)⟩
      else if hi2 : i.1 = r.1 then h
      else u ⟨i.1 - 1, by have := i.2; omega⟩ := by
  rcases eq_or_succAbove r i with hi | ⟨j, hi⟩
  · subst hi; simp
  · subst hi
    rw [insAt_succAbove]
    have hs := succAbove_val r j
    split_ifs with h1 h2
    · congr 1; ext; dsimp; split_ifs at hs <;> omega
    · exfalso; split_ifs at hs <;> omega
    · congr 1; ext; dsimp; split_ifs at hs <;> omega

private lemma insAt_comm {α : Type} {m : ℕ} (r : Fin (m + 2)) (q' : Fin (m + 1)) :
    ∃ (q : Fin (m + 2)) (r' : Fin (m + 1)),
      q = r.succAbove q' ∧ q.succAbove r' = r ∧
      ∀ (p h : α) (u : Fin m → α),
        insAt r p (insAt q' h u) = insAt q h (insAt r' p u) := by
  let q : Fin (m + 2) := r.succAbove q'
  have hqr : r ≠ q := (Fin.succAbove_ne r q').symm
  rcases Fin.exists_succAbove_eq hqr with ⟨r', hr'⟩
  refine ⟨q, r', rfl, hr', fun p h u => ?_⟩
  have hq_val : q.1 = if q'.1 < r.1 then q'.1 else q'.1 + 1 := succAbove_val r q'
  have hr_val : (if r'.1 < q.1 then r'.1 else r'.1 + 1) = r.1 := by
    rw [← succAbove_val q r', hr']
  ext i
  simp only [insAt_val]
  by_cases hlt : q'.1 < r.1
  · simp only [hlt, ↓reduceIte] at hq_val
    have hnot : ¬ (r'.1 < q.1) := by
      intro h1; simp only [h1, ↓reduceIte] at hr_val; omega
    simp only [hnot, ↓reduceIte] at hr_val
    split_ifs <;> first | rfl | omega
  · simp only [hlt, ↓reduceIte] at hq_val
    have h1 : r'.1 < q.1 := by
      by_contra hnot; simp only [hnot, ↓reduceIte] at hr_val; omega
    simp only [h1, ↓reduceIte] at hr_val
    split_ifs <;> first | rfl | omega

/-- A function on `k`-tuples is collision-free if it vanishes on all non-injective tuples. -/
def CollisionFree {k N : ℕ} (f : (Fin k → Fin N) → ℤ) : Prop :=
  ∀ t : Fin k → Fin N, ¬ Function.Injective t → f t = 0

/-- A tuple function is supported on `U ⊆ Fin N` if it vanishes whenever any coordinate lies outside `U`. -/
def SupportedOn {k N : ℕ} (U : Finset (Fin N)) (f : (Fin k → Fin N) → ℤ) : Prop :=
  ∀ t : Fin k → Fin N, (∃ r : Fin k, t r ∉ U) → f t = 0

/-- The `r`-th marginal $\Sigma_r f$, summing over all insertions at slot `r`. -/
def tupleMarginal {k N : ℕ} (r : Fin (k + 1)) (f : (Fin (k + 1) → Fin N) → ℤ)
    (u : Fin k → Fin N) : ℤ :=
  ∑ h : Fin N, f (insAt r h u)

/-- Signed difference atom $\delta_{h, a} - \delta_{h, b}$. -/
def signedAtom {N : ℕ} (a b h : Fin N) : ℤ :=
  (if h = a then 1 else 0) - (if h = b then 1 else 0)

/-- Disjoint cross-polytope `k`-octet $\prod_{r : \mathrm{Fin}\,k} (\delta_{t_r, g(r, \mathrm{false})}
- \delta_{t_r, g(r, \mathrm{true})})$. -/
def tupleOctet {k N : ℕ} (g : Fin k × Bool → Fin N) (t : Fin k → Fin N) : ℤ :=
  ∏ r : Fin k, signedAtom (g (r, false)) (g (r, true)) (t r)

/-- Valid octet data inside `U`: injective `g : Fin k × Bool → Fin N` with image in `U`. -/
def ValidOctetIn {k N : ℕ} (U : Finset (Fin N)) (g : Fin k × Bool → Fin N) : Prop :=
  Function.Injective g ∧ ∀ p : Fin k × Bool, g p ∈ U

/-- Inductive $\mathbb{Z}$-span of valid `k`-octets supported in `U`. -/
inductive InOctetSpan {k N : ℕ} (U : Finset (Fin N)) : ((Fin k → Fin N) → ℤ) → Prop
  | zero : InOctetSpan U 0
  | add {f₁ f₂} : InOctetSpan U f₁ → InOctetSpan U f₂ → InOctetSpan U (f₁ + f₂)
  | neg {f} : InOctetSpan U f → InOctetSpan U (-f)
  | smul (c : ℤ) {g} : ValidOctetIn U g → InOctetSpan U (fun t => c * tupleOctet g t)

private lemma inOctetSpan_mono {k N : ℕ} {U V : Finset (Fin N)} (hUV : U ⊆ V)
    {f : (Fin k → Fin N) → ℤ} (hf : InOctetSpan U f) : InOctetSpan V f := by
  induction hf with
  | zero => exact InOctetSpan.zero
  | add _ _ ih1 ih2 => exact InOctetSpan.add ih1 ih2
  | neg _ ih => exact InOctetSpan.neg ih
  | smul c hg => exact InOctetSpan.smul c ⟨hg.1, fun p => hUV (hg.2 p)⟩

private lemma inOctetSpan_sum {ι : Type} {k N : ℕ} {U : Finset (Fin N)} (s : Finset ι)
    (F : ι → (Fin k → Fin N) → ℤ) (hF : ∀ i ∈ s, InOctetSpan U (F i)) :
    InOctetSpan U (fun t => ∑ i ∈ s, F i t) := by
  induction s using Finset.cons_induction with
  | empty =>
    convert InOctetSpan.zero (k := k) (N := N) (U := U)
    simp
  | cons a s ha ih =>
    have hhead : InOctetSpan U (F a) := hF a (Finset.mem_cons_self a s)
    have htail : InOctetSpan U (fun t => ∑ i ∈ s, F i t) :=
      ih (fun i hi => hF i (Finset.mem_cons.mpr (Or.inr hi)))
    convert InOctetSpan.add hhead htail using 1
    ext t
    exact Finset.sum_cons ha

private lemma sum_signedAtom {N : ℕ} (a b : Fin N) :
    (∑ h : Fin N, signedAtom a b h) = 0 := by
  simp [signedAtom, Finset.sum_sub_distrib]

private lemma signedAtom_ne_zero_iff {N : ℕ} {a b h : Fin N} (hab : a ≠ b) :
    signedAtom a b h ≠ 0 ↔ (h = a ∨ h = b) := by
  unfold signedAtom
  by_cases ha : h = a
  · subst ha; simp [hab]
  · by_cases hb : h = b
    · subst hb; simp [Ne.symm hab]
    · simp [ha, hb]

private lemma tupleOctet_collisionFree {k N : ℕ} {g : Fin k × Bool → Fin N}
    (hg : Function.Injective g) : CollisionFree (tupleOctet g) := by
  intro t hnot
  by_contra hne
  apply hnot
  intro r₁ r₂ heq
  have hprod : ∀ r : Fin k, signedAtom (g (r, false)) (g (r, true)) (t r) ≠ 0 := by
    intro r hr0
    apply hne
    exact Finset.prod_eq_zero (Finset.mem_univ r) hr0
  have hmem : ∀ r : Fin k, ∃ b : Bool, t r = g (r, b) := by
    intro r
    have hab : g (r, false) ≠ g (r, true) := fun h => by
      have := hg h; cases this
    rcases (signedAtom_ne_zero_iff hab).mp (hprod r) with h1 | h2
    · exact ⟨false, h1⟩
    · exact ⟨true, h2⟩
  rcases hmem r₁ with ⟨b₁, hb₁⟩
  rcases hmem r₂ with ⟨b₂, hb₂⟩
  have hgeq : g (r₁, b₁) = g (r₂, b₂) := hb₁.symm.trans (heq.trans hb₂)
  exact congrArg Prod.fst (hg hgeq)

private lemma tupleOctet_supportedOn {k N : ℕ} {U : Finset (Fin N)} {g : Fin k × Bool → Fin N}
    (hg : ValidOctetIn U g) : SupportedOn U (tupleOctet g) := by
  intro t ⟨r, hr⟩
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  unfold signedAtom
  have h1 : t r ≠ g (r, false) := fun h => hr (h ▸ hg.2 (r, false))
  have h2 : t r ≠ g (r, true) := fun h => hr (h ▸ hg.2 (r, true))
  simp [h1, h2]

private lemma tupleMarginal_octet {k N : ℕ} (r : Fin (k + 1)) (g : Fin (k + 1) × Bool → Fin N)
    (u : Fin k → Fin N) :
    tupleMarginal r (tupleOctet g) u = 0 := by
  unfold tupleMarginal tupleOctet
  have hsplit : ∀ h : Fin N,
      (∏ i : Fin (k + 1), signedAtom (g (i, false)) (g (i, true)) (insAt r h u i)) =
        signedAtom (g (r, false)) (g (r, true)) h *
          ∏ i : Fin k,
            signedAtom (g (r.succAbove i, false)) (g (r.succAbove i, true)) (u i) := by
    intro h
    rw [Fin.prod_univ_succAbove _ r]
    simp
  simp_rw [hsplit, ← Finset.sum_mul, sum_signedAtom, zero_mul]

private lemma inOctetSpan_props {k N : ℕ} {U : Finset (Fin N)} {f : (Fin (k + 1) → Fin N) → ℤ}
    (hf : InOctetSpan U f) :
    CollisionFree f ∧ SupportedOn U f ∧ ∀ r : Fin (k + 1), ∀ u, tupleMarginal r f u = 0 := by
  induction hf with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ?_⟩
    simp [tupleMarginal]
  | @add f₁ f₂ _ _ ih1 ih2 =>
    refine ⟨fun t ht => by simp [ih1.1 t ht, ih2.1 t ht],
      fun t ht => by simp [ih1.2.1 t ht, ih2.2.1 t ht], fun r u => ?_⟩
    unfold tupleMarginal
    change (∑ h : Fin N, (f₁ (insAt r h u) + f₂ (insAt r h u))) = 0
    rw [Finset.sum_add_distrib]
    have h1 := ih1.2.2 r u
    have h2 := ih2.2.2 r u
    unfold tupleMarginal at h1 h2
    omega
  | @neg f₀ _ ih =>
    refine ⟨fun t ht => by simp [ih.1 t ht],
      fun t ht => by simp [ih.2.1 t ht], fun r u => ?_⟩
    unfold tupleMarginal
    change (∑ h : Fin N, - f₀ (insAt r h u)) = 0
    rw [Finset.sum_neg_distrib]
    have h1 := ih.2.2 r u
    unfold tupleMarginal at h1
    omega
  | smul c hg =>
    refine ⟨fun t ht => by simp [tupleOctet_collisionFree hg.1 t ht],
      fun t ht => by simp [tupleOctet_supportedOn hg t ht], fun r u => ?_⟩
    show (∑ h : Fin N, c * tupleOctet _ (insAt r h u)) = 0
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right c (tupleMarginal_octet r _ u)

/-- Insert a new pair `(a, b)` at slot `r : Fin (k + 1)` into an octet `g : Fin k × Bool → Fin N`. -/
def insertOctetPair {k N : ℕ} (r : Fin (k + 1)) (a b : Fin N)
    (g : Fin k × Bool → Fin N) : Fin (k + 1) × Bool → Fin N :=
  fun pb => (insAt r (fun bl : Bool => if bl then b else a) (fun i bl => g (i, bl)) pb.1) pb.2

private lemma tupleOctet_insertOctetPair {k N : ℕ} (r : Fin (k + 1)) (a b : Fin N)
    (g : Fin k × Bool → Fin N) (t : Fin (k + 1) → Fin N) :
    tupleOctet (insertOctetPair r a b g) t =
      signedAtom a b (t r) * tupleOctet g (remAt r t) := by
  unfold tupleOctet insertOctetPair
  rw [Fin.prod_univ_succAbove _ r]
  simp [remAt]

private lemma validOctetIn_insertOctetPair {k N : ℕ} {U : Finset (Fin N)}
    (r : Fin (k + 1)) {a b : Fin N} {g : Fin k × Bool → Fin N}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (hg : ValidOctetIn U g)
    (hna : ∀ p, g p ≠ a) (hnb : ∀ p, g p ≠ b) :
    ValidOctetIn U (insertOctetPair r a b g) := by
  refine ⟨?_, ?_⟩
  · intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
    unfold insertOctetPair at heq
    rcases eq_or_succAbove r i₁ with hi₁ | ⟨j₁, hi₁⟩ <;>
      rcases eq_or_succAbove r i₂ with hi₂ | ⟨j₂, hi₂⟩
    · subst hi₁ hi₂
      simp only [insAt_same] at heq
      cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (hab heq)
      · exact False.elim (hab heq.symm)
      · rfl
    · subst hi₁ hi₂
      simp only [insAt_same, insAt_succAbove] at heq
      cases b₁
      · exact False.elim (hna (j₂, b₂) heq.symm)
      · exact False.elim (hnb (j₂, b₂) heq.symm)
    · subst hi₁ hi₂
      simp only [insAt_same, insAt_succAbove] at heq
      cases b₂
      · exact False.elim (hna (j₁, b₁) heq)
      · exact False.elim (hnb (j₁, b₁) heq)
    · subst hi₁ hi₂
      simp only [insAt_succAbove] at heq
      rcases Prod.mk.inj (hg.1 heq) with ⟨rfl, rfl⟩
      rfl
  · intro ⟨i, bl⟩
    unfold insertOctetPair
    rcases eq_or_succAbove r i with hi | ⟨j, hi⟩
    · subst hi
      simp only [insAt_same]
      cases bl <;> assumption
    · subst hi
      simp only [insAt_succAbove]
      exact hg.2 (j, bl)

private lemma exists_unused_in {k N : ℕ} {U : Finset (Fin N)}
    (g : Fin k × Bool → Fin N) (hcard : 2 * k < U.card) :
    ∃ y ∈ U, ∀ p : Fin k × Bool, g p ≠ y := by
  have himg : (Finset.univ.image g).card ≤ 2 * k := by
    refine Finset.card_image_le.trans ?_
    simp [mul_comm]
  have hsub : (U \ Finset.univ.image g).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : U.card ≤ (Finset.univ.image g).card :=
      Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  rcases hsub with ⟨y, hy⟩
  rw [Finset.mem_sdiff] at hy
  refine ⟨y, hy.1, fun p hp => hy.2 ?_⟩
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩

private lemma lift_inOctetSpan_insertSlot {k N : ℕ} {U : Finset (Fin N)} {p : Fin N}
    (hp : p ∈ U) (r : Fin (k + 1)) (hcard : 2 * k < (U.erase p).card)
    {g : (Fin k → Fin N) → ℤ} (hg : InOctetSpan (U.erase p) g) :
    ∃ F : (Fin (k + 1) → Fin N) → ℤ,
      InOctetSpan U F ∧
      (∀ t : Fin (k + 1) → Fin N, t r = p → F t = g (remAt r t)) ∧
      (∀ t : Fin (k + 1) → Fin N, ∀ q : Fin (k + 1), q ≠ r → t q = p → F t = 0) := by
  induction hg with
  | zero =>
    exact ⟨0, InOctetSpan.zero, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  | add _ _ ih1 ih2 =>
    rcases ih1 with ⟨F₁, hF₁, h1a, h1b⟩
    rcases ih2 with ⟨F₂, hF₂, h2a, h2b⟩
    refine ⟨F₁ + F₂, InOctetSpan.add hF₁ hF₂,
      fun t ht => by simp [h1a t ht, h2a t ht],
      fun t q hqr htq => by simp [h1b t q hqr htq, h2b t q hqr htq]⟩
  | neg _ ih =>
    rcases ih with ⟨F, hF, ha, hb⟩
    refine ⟨-F, InOctetSpan.neg hF,
      fun t ht => by simp [ha t ht],
      fun t q hqr htq => by simp [hb t q hqr htq]⟩
  | @smul c g₀ hg₀ =>
    rcases exists_unused_in g₀ hcard with ⟨y, hy, hny⟩
    have hyU : y ∈ U := Finset.mem_of_mem_erase hy
    have hyp : p ≠ y := (Finset.ne_of_mem_erase hy).symm
    have hg₀U : ValidOctetIn U g₀ := ⟨hg₀.1, fun x => Finset.mem_of_mem_erase (hg₀.2 x)⟩
    have hnp : ∀ x, g₀ x ≠ p := fun x => Finset.ne_of_mem_erase (hg₀.2 x)
    have hvalid : ValidOctetIn U (insertOctetPair r p y g₀) :=
      validOctetIn_insertOctetPair r hp hyU hyp hg₀U hnp hny
    refine ⟨fun t => c * tupleOctet (insertOctetPair r p y g₀) t,
      InOctetSpan.smul c hvalid, ?_, ?_⟩
    · intro t htr
      dsimp only
      rw [tupleOctet_insertOctetPair, htr]
      simp [signedAtom, hyp]
    · intro t q hqr htq
      dsimp only
      rw [tupleOctet_insertOctetPair]
      rcases Fin.exists_succAbove_eq hqr with ⟨q', hq'⟩
      have hout : (remAt r t) q' ∉ U.erase p := by
        simp [remAt, hq', htq]
      rw [tupleOctet_supportedOn hg₀ (remAt r t) ⟨q', hout⟩, mul_zero, mul_zero]

private lemma prependFixedPair_inOctetSpan {k N : ℕ} {U V : Finset (Fin N)} {a b : Fin N}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (hV : V ⊆ (U.erase a).erase b)
    {g : (Fin k → Fin N) → ℤ} (hg : InOctetSpan V g) :
    InOctetSpan U (fun t : Fin (k + 1) → Fin N => signedAtom a b (t 0) * g (remAt 0 t)) := by
  induction hg with
  | zero =>
    convert InOctetSpan.zero (k := k + 1) (N := N) (U := U)
    simp
  | @add f₁ f₂ _ _ ih1 ih2 =>
    convert InOctetSpan.add ih1 ih2 using 1
    ext t
    dsimp
    ring
  | @neg f₀ _ ih =>
    convert InOctetSpan.neg ih using 1
    ext t
    dsimp
    ring
  | @smul c g₀ hg₀ =>
    have hg₀U : ValidOctetIn U g₀ := by
      refine ⟨hg₀.1, fun x => ?_⟩
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hV (hg₀.2 x)))
    have hna : ∀ x, g₀ x ≠ a := fun x =>
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hV (hg₀.2 x)))
    have hnb : ∀ x, g₀ x ≠ b := fun x =>
      Finset.ne_of_mem_erase (hV (hg₀.2 x))
    have hvalid : ValidOctetIn U (insertOctetPair 0 a b g₀) :=
      validOctetIn_insertOctetPair 0 ha hb hab hg₀U hna hnb
    convert InOctetSpan.smul c hvalid using 1
    ext t
    dsimp only
    rw [tupleOctet_insertOctetPair]
    ring

private lemma slice_props {m N : ℕ} {U : Finset (Fin N)} {p : Fin N}
    (r : Fin (m + 2)) {f : (Fin (m + 2) → Fin N) → ℤ}
    (hcf : CollisionFree f) (hsup : SupportedOn U f)
    (hmarg : ∀ q : Fin (m + 2), ∀ u, tupleMarginal q f u = 0) :
    let g : (Fin (m + 1) → Fin N) → ℤ := fun w => f (insAt r p w)
    CollisionFree g ∧ SupportedOn (U.erase p) g ∧
      ∀ q' : Fin (m + 1), ∀ u, tupleMarginal q' g u = 0 := by
  intro g
  refine ⟨?_, ?_, ?_⟩
  · intro w hnot
    apply hcf
    intro hinj
    apply hnot
    intro i₁ i₂ heq
    have : insAt r p w (r.succAbove i₁) = insAt r p w (r.succAbove i₂) := by
      simpa using heq
    exact Fin.succAbove_right_injective (hinj this)
  · intro w ⟨i, hi⟩
    rw [Finset.mem_erase, not_and_or, not_not] at hi
    rcases hi with rfl | hnotU
    · apply hcf
      intro hinj
      have hsame : insAt r (w i) w r = insAt r (w i) w (r.succAbove i) := by simp
      exact Fin.succAbove_ne r i (hinj hsame).symm
    · apply hsup
      exact ⟨r.succAbove i, by simpa using hnotU⟩
  · intro q' u
    rcases insAt_comm (α := Fin N) r q' with ⟨q, r', _, _, hcomm⟩
    dsimp [g, tupleMarginal]
    simp_rw [hcomm p _ u]
    exact hmarg q (insAt r' p u)

/-- **Main Octet Decomposition Theorem**:
Every collision-free function `f : (Fin (m + 1) → Fin N) → ℤ` supported on `U`
(`2 * (m + 1) ≤ U.card`) with all `m + 1` marginals equal to `0` lies in `InOctetSpan U f`. -/
theorem octet_decomposition (m : ℕ) :
    ∀ {N : ℕ} (U : Finset (Fin N)) (f : (Fin (m + 1) → Fin N) → ℤ),
      2 * (m + 1) ≤ U.card →
      CollisionFree f →
      SupportedOn U f →
      (∀ r : Fin (m + 1), ∀ u, tupleMarginal r f u = 0) →
      InOctetSpan U f := by
  induction m with
  | zero =>
    intro N U f hcard _ hsup hmarg
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨p, hp⟩
    let gx : Fin N → (Fin 1 × Bool → Fin N) :=
      fun x pb => if pb.2 then p else x
    have hgx : ∀ x ∈ U.erase p, ValidOctetIn U (gx x) := by
      intro x hx
      have hxp : x ≠ p := Finset.ne_of_mem_erase hx
      have hxU : x ∈ U := Finset.mem_of_mem_erase hx
      refine ⟨?_, ?_⟩
      · intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
        have hi : i₁ = i₂ := Fin.ext (by omega)
        subst hi
        dsimp [gx] at heq
        cases b₁ <;> cases b₂
        · rfl
        · exact False.elim (hxp heq)
        · exact False.elim (hxp heq.symm)
        · rfl
      · intro ⟨_, b⟩
        dsimp [gx]
        cases b <;> assumption
    let F : (Fin 1 → Fin N) → ℤ :=
      fun t => ∑ x ∈ U.erase p, f (fun _ => x) * tupleOctet (gx x) t
    have hFspan : InOctetSpan U F :=
      inOctetSpan_sum (U.erase p) (fun x t => f (fun _ => x) * tupleOctet (gx x) t)
        (fun x hx => InOctetSpan.smul (f (fun _ => x)) (hgx x hx))
    have hFeq : F = f := by
      ext t
      have ht : t = (fun _ => t 0) := by
        funext i; exact congrArg t (Fin.ext (by omega))
      dsimp [F, tupleOctet, gx]
      simp only [Fin.prod_univ_one]
      by_cases htU : t 0 ∈ U
      · by_cases htp : t 0 = p
        · have hterm : ∀ x ∈ U.erase p,
              f (fun _ => x) * signedAtom x p (t 0) = - f (fun _ => x) := by
            intro x hx
            have hxp : p ≠ x := (Finset.ne_of_mem_erase hx).symm
            simp [htp, signedAtom, hxp]
          rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
          have hsum0 : (∑ x : Fin N, f (fun _ => x)) = 0 := by
            have h0 := hmarg 0 Fin.elim0
            dsimp [tupleMarginal] at h0
            rw [← h0]
            refine Finset.sum_congr rfl (fun x _ => congrArg f ?_)
            ext i
            have hi0 : i = 0 := Fin.ext (by omega)
            subst hi0; simp
          have hsumU : (∑ x ∈ U, f (fun _ => x)) = 0 := by
            rw [← hsum0]
            refine Finset.sum_subset (Finset.subset_univ U) (fun x _ hxnot => ?_)
            exact hsup (fun _ => x) ⟨0, hxnot⟩
          have hadd := Finset.add_sum_erase U (fun x => f (fun _ => x)) hp
          rw [hsumU] at hadd
          have : - ∑ x ∈ U.erase p, f (fun _ => x) = f (fun _ => p) := by linarith
          rw [this, ← htp, ← ht]
        · have hmem : t 0 ∈ U.erase p := Finset.mem_erase.mpr ⟨htp, htU⟩
          rw [Finset.sum_eq_single (t 0)]
          · simp [signedAtom, htp, ← ht]
          · intro x _ hxt
            simp [signedAtom, hxt.symm, htp]
          · intro hnot; exact False.elim (hnot hmem)
      · have hterm : ∀ x ∈ U.erase p, f (fun _ => x) * signedAtom x p (t 0) = 0 := by
          intro x hx
          have h1 : t 0 ≠ x := fun h => htU (h ▸ Finset.mem_of_mem_erase hx)
          have h2 : t 0 ≠ p := fun h => htU (h ▸ hp)
          simp [signedAtom, h1, h2]
        rw [Finset.sum_eq_zero hterm]
        exact (hsup t ⟨0, htU⟩).symm
    rwa [← hFeq]
  | succ m ih =>
    -- First establish the single-element peeling lemma using `ih`
    have hpeel : ∀ {N : ℕ} (U : Finset (Fin N)) (p : Fin N) (hp : p ∈ U)
        (f : (Fin (m + 2) → Fin N) → ℤ),
        2 * (m + 2) ≤ U.card →
        CollisionFree f → SupportedOn U f →
        (∀ r : Fin (m + 2), ∀ u, tupleMarginal r f u = 0) →
        ∃ F : (Fin (m + 2) → Fin N) → ℤ,
          InOctetSpan U F ∧ SupportedOn (U.erase p) (f - F) := by
      intro N U p hp f hcard hcf hsup hmarg
      have hcard_er : 2 * (m + 1) < (U.erase p).card := by
        rw [Finset.card_erase_of_mem hp]; omega
      have hstep : ∀ s : ℕ, s ≤ m + 2 →
          ∃ F : (Fin (m + 2) → Fin N) → ℤ,
            InOctetSpan U F ∧
            ∀ (t : Fin (m + 2) → Fin N) (q : Fin (m + 2)), q.1 < s → t q = p → (f - F) t = 0 := by
        intro s hs
        induction s with
        | zero =>
          exact ⟨0, InOctetSpan.zero, fun _ _ hlt _ => False.elim (Nat.not_lt_zero _ hlt)⟩
        | succ s ihs =>
          rcases ihs (Nat.le_of_succ_le hs) with ⟨F₀, hF₀, hvan₀⟩
          let f₀ := f - F₀
          have hF₀p := inOctetSpan_props hF₀
          have hcf₀ : CollisionFree f₀ := fun t ht => by
            dsimp [f₀]; rw [hcf t ht, hF₀p.1 t ht, sub_zero]
          have hsup₀ : SupportedOn U f₀ := fun t ht => by
            dsimp [f₀]; rw [hsup t ht, hF₀p.2.1 t ht, sub_zero]
          have hmarg₀ : ∀ q : Fin (m + 2), ∀ u, tupleMarginal q f₀ u = 0 := fun q u => by
            dsimp [f₀, tupleMarginal]
            rw [Finset.sum_sub_distrib]
            show tupleMarginal q f u - tupleMarginal q F₀ u = 0
            rw [hmarg q u, hF₀p.2.2 q u, sub_zero]
          let r : Fin (m + 2) := ⟨s, hs⟩
          have hsl := slice_props (p := p) r hcf₀ hsup₀ hmarg₀
          have hgspan : InOctetSpan (U.erase p) (fun w => f₀ (insAt r p w)) :=
            ih (U.erase p) _ (Nat.le_of_lt hcard_er) hsl.1 hsl.2.1 hsl.2.2
          rcases lift_inOctetSpan_insertSlot hp r hcard_er hgspan with ⟨Δ, hΔ, hΔsame, hΔother⟩
          refine ⟨F₀ + Δ, InOctetSpan.add hF₀ hΔ, ?_⟩
          intro t q hqlt htq
          have heq_sub : (f - (F₀ + Δ)) t = f₀ t - Δ t := by dsimp [f₀]; ring
          rw [heq_sub]
          by_cases hqs : q.1 < s
          · have hqr : q ≠ r := fun h => by
              have : q.1 = s := congrArg Fin.val h
              omega
            change (f - F₀) t - Δ t = 0
            rw [hvan₀ t q hqs htq, hΔother t q hqr htq, sub_zero]
          · have hqr : q = r := Fin.ext (show q.1 = s by omega)
            rw [hqr] at htq
            rw [hΔsame t htq, insAt_remAt r t htq, sub_self]
      rcases hstep (m + 2) (le_refl _) with ⟨F, hF, hvan⟩
      refine ⟨F, hF, ?_⟩
      intro t ⟨q, hq⟩
      rw [Finset.mem_erase, not_and_or, not_not] at hq
      rcases hq with htp | hnotU
      · exact hvan t q q.2 htp
      · have hFp := inOctetSpan_props hF
        show f t - F t = 0
        rw [hsup t ⟨q, hnotU⟩, hFp.2.1 t ⟨q, hnotU⟩, sub_zero]
    -- Now induct on `d := U.card - 2 * (m + 2)`
    intro N U f hcard
    suffices hgen : ∀ d : ℕ, ∀ (U : Finset (Fin N)) (f : (Fin (m + 2) → Fin N) → ℤ),
        2 * (m + 2) ≤ U.card → U.card - 2 * (m + 2) = d →
        CollisionFree f → SupportedOn U f →
        (∀ r : Fin (m + 2), ∀ u, tupleMarginal r f u = 0) →
        InOctetSpan U f by
      exact fun hcf hsup hmarg => hgen (U.card - 2 * (m + 2)) U f hcard rfl hcf hsup hmarg
    intro d
    induction d with
    | zero =>
      intro U f hcard hd hcf hsup hmarg
      have hUcard : U.card = 2 * (m + 2) := by omega
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨p, hp⟩
      rcases hpeel U p hp f hcard hcf hsup hmarg with ⟨F, hF, hsup'⟩
      let f' := f - F
      have hFp := inOctetSpan_props hF
      have hcf' : CollisionFree f' := fun t ht => by
        dsimp [f']; rw [hcf t ht, hFp.1 t ht, sub_zero]
      have hmarg' : ∀ q : Fin (m + 2), ∀ u, tupleMarginal q f' u = 0 := fun q u => by
        dsimp [f', tupleMarginal]; rw [Finset.sum_sub_distrib]
        show tupleMarginal q f u - tupleMarginal q F u = 0
        rw [hmarg q u, hFp.2.2 q u, sub_zero]
      let U' := U.erase p
      have hU'card : U'.card = 2 * m + 3 := by
        dsimp [U']; rw [Finset.card_erase_of_mem hp]; omega
      have hslice_span : ∀ x₀ ∈ U',
          InOctetSpan U
            (fun t : Fin (m + 2) → Fin N =>
              signedAtom x₀ p (t 0) * f' (insAt 0 x₀ (remAt 0 t))) := by
        intro x₀ hx₀
        have hsl := slice_props (U := U') (p := x₀) 0 hcf' hsup' hmarg'
        have hcard2 : 2 * (m + 1) ≤ (U'.erase x₀).card := by
          rw [Finset.card_erase_of_mem hx₀]; omega
        have hsp := ih (U'.erase x₀) _ hcard2 hsl.1 hsl.2.1 hsl.2.2
        have hx₀U : x₀ ∈ U := Finset.mem_of_mem_erase hx₀
        have hx₀p : x₀ ≠ p := Finset.ne_of_mem_erase hx₀
        have hsub : U'.erase x₀ ⊆ (U.erase x₀).erase p := by
          intro z hz
          simp only [U', Finset.mem_erase] at hz ⊢
          exact ⟨hz.2.1, hz.1, hz.2.2⟩
        exact prependFixedPair_inOctetSpan hx₀U hp hx₀p hsub hsp
      let G : (Fin (m + 2) → Fin N) → ℤ :=
        fun t => ∑ x₀ ∈ U', signedAtom x₀ p (t 0) * f' (insAt 0 x₀ (remAt 0 t))
      have hGspan : InOctetSpan U G := inOctetSpan_sum U' _ hslice_span
      have hGeq : G = f' := by
        ext t
        dsimp [G]
        by_cases ht0U' : t 0 ∈ U'
        · rw [Finset.sum_eq_single (t 0)]
          · have htp : t 0 ≠ p := Finset.ne_of_mem_erase ht0U'
            rw [insAt_remAt 0 t rfl]
            simp [signedAtom, htp]
          · intro x₀ hx₀ hne0
            have htp : t 0 ≠ p := Finset.ne_of_mem_erase ht0U'
            simp [signedAtom, hne0.symm, htp]
          · intro hnot; exact False.elim (hnot ht0U')
        · by_cases htp : t 0 = p
          · have hterm : ∀ x₀ ∈ U',
                signedAtom x₀ p (t 0) * f' (insAt 0 x₀ (remAt 0 t)) =
                  - f' (insAt 0 x₀ (remAt 0 t)) := by
              intro x₀ hx₀
              have hpx : p ≠ x₀ := (Finset.ne_of_mem_erase hx₀).symm
              simp [htp, signedAtom, hpx]
            rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
            have hsumU' : (∑ x₀ ∈ U', f' (insAt 0 x₀ (remAt 0 t))) = 0 := by
              rw [← hmarg' 0 (remAt 0 t)]
              dsimp [tupleMarginal]
              refine Finset.sum_subset (Finset.subset_univ U') (fun x _ hxnot => ?_)
              have hxnot' : x ∉ U.erase p := hxnot
              exact hsup' (insAt 0 x (remAt 0 t)) ⟨0, by simpa using hxnot'⟩
            rw [hsumU', neg_zero]
            exact (hsup' t ⟨0, ht0U'⟩).symm
          · have ht0U : t 0 ∉ U := by
              intro hmem
              exact ht0U' (Finset.mem_erase.mpr ⟨htp, hmem⟩)
            have hterm : ∀ x₀ ∈ U',
                signedAtom x₀ p (t 0) * f' (insAt 0 x₀ (remAt 0 t)) = 0 := by
              intro x₀ hx₀
              have h1 : t 0 ≠ x₀ := fun h => ht0U (h ▸ Finset.mem_of_mem_erase hx₀)
              simp [signedAtom, h1, htp]
            rw [Finset.sum_eq_zero hterm]
            exact (hsup' t ⟨0, ht0U'⟩).symm
      rw [hGeq] at hGspan
      have hsum : F + f' = f := by dsimp [f']; ext t; simp
      rw [← hsum]
      exact InOctetSpan.add hF hGspan
    | succ d ihd =>
      intro U f hcard hd hcf hsup hmarg
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨p, hp⟩
      rcases hpeel U p hp f hcard hcf hsup hmarg with ⟨F, hF, hsup'⟩
      let f' := f - F
      have hFp := inOctetSpan_props hF
      have hcf' : CollisionFree f' := fun t ht => by
        dsimp [f']; rw [hcf t ht, hFp.1 t ht, sub_zero]
      have hmarg' : ∀ q : Fin (m + 2), ∀ u, tupleMarginal q f' u = 0 := fun q u => by
        dsimp [f', tupleMarginal]; rw [Finset.sum_sub_distrib]
        show tupleMarginal q f u - tupleMarginal q F u = 0
        rw [hmarg q u, hFp.2.2 q u, sub_zero]
      have hcard' : 2 * (m + 2) ≤ (U.erase p).card := by
        rw [Finset.card_erase_of_mem hp]; omega
      have hd' : (U.erase p).card - 2 * (m + 2) = d := by
        rw [Finset.card_erase_of_mem hp]; omega
      have hf'span : InOctetSpan U f' :=
        inOctetSpan_mono (Finset.erase_subset p U)
          (ihd (U.erase p) f' hcard' hd' hcf' hsup' hmarg')
      have hsum : F + f' = f := by dsimp [f']; ext t; simp
      rw [← hsum]
      exact InOctetSpan.add hF hf'span

/-! ### Part 2: Lifting tuple tensors from degree `s` to `s + 1` for `2 * d ≤ N + 1` -/

private lemma lift_octetSpan_with_free_mid {l N : ℕ} {U : Finset (Fin N)}
    (hcard : 2 * (l + 1) < U.card)
    {G : (Fin (l + 1) → Fin N) → ℤ} (hG : InOctetSpan U G) :
    ∃ L : (Fin (l + 1) → Fin N) → Fin N → ℤ,
      (∀ pref mid, L pref mid ≠ 0 →
        Function.Injective pref ∧ (∀ i, pref i ∈ U) ∧ mid ∈ U ∧ (∀ i, pref i ≠ mid)) ∧
      (∀ pref, (∑ mid : Fin N, L pref mid) = G pref) ∧
      (∀ (q : Fin (l + 1)) (w : Fin l → Fin N) (mid : Fin N),
        (∑ h : Fin N, L (insAt q h w) mid) = 0) := by
  induction hG with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ h => False.elim (h rfl), ?_, ?_⟩
    · intro _; simp
    · intro _ _ _; simp
  | @add f₁ f₂ _ _ ih1 ih2 =>
    rcases ih1 with ⟨L₁, h1a, h1b, h1c⟩
    rcases ih2 with ⟨L₂, h2a, h2b, h2c⟩
    refine ⟨fun p m => L₁ p m + L₂ p m, ?_, ?_, ?_⟩
    · intro pref mid hne
      by_cases h1 : L₁ pref mid ≠ 0
      · exact h1a pref mid h1
      · have h10 : L₁ pref mid = 0 := Classical.not_not.mp h1
        have h2 : L₂ pref mid ≠ 0 := fun h0 => hne (by simp [h10, h0])
        exact h2a pref mid h2
    · intro pref; simp [Finset.sum_add_distrib, h1b pref, h2b pref]
    · intro q w mid; simp [Finset.sum_add_distrib, h1c q w mid, h2c q w mid]
  | @neg f₀ _ ih =>
    rcases ih with ⟨L₀, ha, hb, hc⟩
    refine ⟨fun p m => - L₀ p m, ?_, ?_, ?_⟩
    · intro pref mid hne; exact ha pref mid (fun h0 => hne (by simp [h0]))
    · intro pref; simp [hb pref]
    · intro q w mid; simp [hc q w mid]
  | @smul c g₀ hg₀ =>
    rcases exists_unused_in g₀ hcard with ⟨z, hzU, hnz⟩
    refine ⟨fun pref mid => if mid = z then c * tupleOctet g₀ pref else 0, ?_, ?_, ?_⟩
    · intro pref mid hne
      by_cases hmz : mid = z
      · subst hmz
        simp only [↓reduceIte] at hne
        have hoct : tupleOctet g₀ pref ≠ 0 := fun h0 => hne (by simp [h0])
        have hinj : Function.Injective pref := by
          by_contra hnot
          exact hoct (tupleOctet_collisionFree hg₀.1 pref hnot)
        have hinU : ∀ i, pref i ∈ U := by
          intro i
          by_contra hnotU
          exact hoct (tupleOctet_supportedOn hg₀ pref ⟨i, hnotU⟩)
        have hnez : ∀ i, pref i ≠ mid := by
          intro i heq
          apply hoct
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          unfold signedAtom
          have h1 : pref i ≠ g₀ (i, false) := by rw [heq]; exact (hnz (i, false)).symm
          have h2 : pref i ≠ g₀ (i, true) := by rw [heq]; exact (hnz (i, true)).symm
          simp [h1, h2]
        exact ⟨hinj, hinU, hzU, hnez⟩
      · simp [hmz] at hne
    · intro pref; simp
    · intro q w mid
      by_cases hmz : mid = z
      · subst hmz
        simp only [↓reduceIte, ← Finset.mul_sum]
        exact mul_eq_zero_of_right c (tupleMarginal_octet q g₀ w)
      · simp [hmz]

private def uPref {m N : ℕ} (l : ℕ) (hl : l ≤ m) (u : Fin (m + 1) → Fin N) :
    Fin (l + 1) → Fin N :=
  fun i => u ⟨i.1, by omega⟩

private def uSuf {m N : ℕ} (l : ℕ) (hl : l ≤ m) (u : Fin (m + 1) → Fin N) :
    Fin (m - l) → Fin N :=
  fun j => u ⟨l + 1 + j.1, by omega⟩

private def joinPrefSuf {m N : ℕ} (l : ℕ) (_hl : l ≤ m)
    (pref : Fin (l + 1) → Fin N) (suf : Fin (m - l) → Fin N) :
    Fin (m + 1) → Fin N :=
  fun i => if hi : i.1 < l + 1 then pref ⟨i.1, hi⟩ else suf ⟨i.1 - (l + 1), by omega⟩

private def tPref {m N : ℕ} (l : ℕ) (hl : l ≤ m) (t : Fin (m + 2) → Fin N) :
    Fin (l + 1) → Fin N :=
  fun i => t ⟨i.1, by omega⟩

private def tMid {m N : ℕ} (l : ℕ) (hl : l ≤ m) (t : Fin (m + 2) → Fin N) : Fin N :=
  t ⟨l + 1, by omega⟩

private def tSuf {m N : ℕ} (l : ℕ) (hl : l ≤ m) (t : Fin (m + 2) → Fin N) :
    Fin (m - l) → Fin N :=
  fun j => t ⟨l + 2 + j.1, by omega⟩

private lemma joinPrefSuf_uPref_uSuf {m N : ℕ} (l : ℕ) (hl : l ≤ m)
    (u : Fin (m + 1) → Fin N) :
    joinPrefSuf l hl (uPref l hl u) (uSuf l hl u) = u := by
  funext i
  dsimp [joinPrefSuf, uPref, uSuf]
  split_ifs with hi
  · rfl
  · congr 1; exact Fin.ext (by dsimp; omega)

private lemma joinPrefSuf_insAt {m N : ℕ} (l : ℕ) (hl : l ≤ m)
    (q : Fin (l + 1)) (h : Fin N) (w : Fin l → Fin N) (suf : Fin (m - l) → Fin N) :
    joinPrefSuf l hl (insAt q h w) suf =
      insAt ⟨q.1, by omega⟩ h
        (fun i : Fin m => if hi : i.1 < l then w ⟨i.1, hi⟩ else suf ⟨i.1 - l, by omega⟩) := by
  funext i
  simp only [joinPrefSuf, insAt_val]
  split_ifs <;> first | rfl | omega | (congr 1; exact Fin.ext (by dsimp; omega))

private lemma extend_tensor_level {m N : ℕ} (hN : 2 * (m + 1) + 1 ≤ N)
    (prev : (Fin (m + 1) → Fin N) → ℤ)
    (hcf : CollisionFree prev)
    (hcompat : ∀ q₁ q₂ : Fin (m + 1), ∀ w : Fin m → Fin N,
      tupleMarginal q₁ prev w = tupleMarginal q₂ prev w) :
    ∃ next : (Fin (m + 2) → Fin N) → ℤ,
      CollisionFree next ∧
      ∀ r : Fin (m + 2), ∀ u : Fin (m + 1) → Fin N, tupleMarginal r next u = prev u := by
  have hstep : ∀ k : ℕ, k ≤ m + 2 →
      ∃ B : (Fin (m + 2) → Fin N) → ℤ,
        CollisionFree B ∧
        ∀ r : Fin (m + 2), r.1 < k → ∀ u : Fin (m + 1) → Fin N,
          tupleMarginal r B u = prev u := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨0, fun _ _ => rfl, fun _ hlt _ => False.elim (Nat.not_lt_zero _ hlt)⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨B, hBcf, hBmarg⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hex : ∀ u : Fin (m + 1) → Fin N, ∃ h : Fin N, ∀ i : Fin (m + 1), u i ≠ h := by
          intro u
          have himg : (Finset.univ.image u).card ≤ m + 1 := Finset.card_image_le.trans (by simp)
          have hne : ((Finset.univ : Finset (Fin N)) \ Finset.univ.image u).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
            simp only [Finset.card_univ, Fintype.card_fin] at hle
            omega
          rcases hne with ⟨h, hh⟩
          rw [Finset.mem_sdiff] at hh
          refine ⟨h, fun i hi => hh.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)⟩
        choose h₀ hh₀ using hex
        let B₁ : (Fin (m + 2) → Fin N) → ℤ :=
          fun t => if t 0 = h₀ (remAt 0 t) then prev (remAt 0 t) else 0
        refine ⟨B₁, ?_, ?_⟩
        · intro t hnot
          dsimp [B₁]
          split_ifs with ht0
          · by_contra hne
            have hrem_inj : Function.Injective (remAt 0 t) := by
              by_contra hnotrem
              exact hne (hcf (remAt 0 t) hnotrem)
            apply hnot
            intro i₁ i₂ heq
            rcases eq_or_succAbove 0 i₁ with hi₁ | ⟨j₁, hi₁⟩ <;>
              rcases eq_or_succAbove 0 i₂ with hi₂ | ⟨j₂, hi₂⟩
            · subst hi₁ hi₂; rfl
            · subst hi₁ hi₂
              exfalso
              exact hh₀ (remAt 0 t) j₂ (heq.symm.trans ht0)
            · subst hi₁ hi₂
              exfalso
              exact hh₀ (remAt 0 t) j₁ (heq.trans ht0)
            · subst hi₁ hi₂
              exact congrArg ((0 : Fin (m + 2)).succAbove) (hrem_inj heq)
          · rfl
        · intro r hr u
          have hr0 : r = 0 := Fin.ext (by simpa using hr)
          subst hr0
          dsimp [tupleMarginal, B₁]
          simp only [insAt_same, remAt_insAt]
          simp
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hlm : l ≤ m := by omega
        let r : Fin (m + 2) := ⟨l + 1, hk⟩
        let R : (Fin (m + 1) → Fin N) → ℤ := fun u => prev u - tupleMarginal r B u
        have hRcf : CollisionFree R := by
          intro u hnot
          dsimp [R, tupleMarginal]
          have hB0 : ∀ h : Fin N, B (insAt r h u) = 0 := by
            intro h
            apply hBcf
            intro hinj
            apply hnot
            intro i₁ i₂ heq
            have : insAt r h u (r.succAbove i₁) = insAt r h u (r.succAbove i₂) := by
              simpa using heq
            exact Fin.succAbove_right_injective (hinj this)
          simp [hcf u hnot, hB0]
        have hRmarg : ∀ (q₀ : Fin (m + 1)), q₀.1 < l + 1 → ∀ w : Fin m → Fin N,
            tupleMarginal q₀ R w = 0 := by
          intro q₀ hq₀ w
          let q_big : Fin (m + 2) := ⟨q₀.1, by omega⟩
          let r_small : Fin (m + 1) := ⟨l, by omega⟩
          have hcomm_xy : ∀ x y : Fin N,
              insAt r y (insAt q₀ x w) = insAt q_big x (insAt r_small y w) := by
            intro x y
            funext i
            simp only [insAt_val]
            have hqv : q_big.1 = q₀.1 := rfl
            have hrv : r.1 = l + 1 := rfl
            have hrs : r_small.1 = l := rfl
            split_ifs <;> first | rfl | omega
          dsimp [tupleMarginal, R]
          rw [Finset.sum_sub_distrib]
          simp_rw [hcomm_xy]
          rw [Finset.sum_comm]
          have hinner : ∀ y : Fin N,
              (∑ x : Fin N, B (insAt q_big x (insAt r_small y w))) =
                prev (insAt r_small y w) :=
            fun y => hBmarg q_big hq₀ (insAt r_small y w)
          simp_rw [hinner]
          change tupleMarginal q₀ prev w - tupleMarginal r_small prev w = 0
          rw [hcompat q₀ r_small w, sub_self]
        -- For every injective suffix `suf`, lift `R_suf` via `octet_decomposition`
        have hSufLift : ∀ (suf : Fin (m - l) → Fin N), Function.Injective suf →
            let Usuf : Finset (Fin N) := Finset.univ \ Finset.univ.image suf
            ∃ L : (Fin (l + 1) → Fin N) → Fin N → ℤ,
              (∀ pref mid, L pref mid ≠ 0 →
                Function.Injective pref ∧ (∀ i, pref i ∈ Usuf) ∧
                mid ∈ Usuf ∧ (∀ i, pref i ≠ mid)) ∧
              (∀ pref, (∑ mid : Fin N, L pref mid) = R (joinPrefSuf l hlm pref suf)) ∧
              (∀ (q : Fin (l + 1)) (w : Fin l → Fin N) (mid : Fin N),
                (∑ h : Fin N, L (insAt q h w) mid) = 0) := by
          intro suf hsuf_inj
          let Usuf : Finset (Fin N) := Finset.univ \ Finset.univ.image suf
          have himg : (Finset.univ.image suf).card ≤ m - l :=
            Finset.card_image_le.trans (by simp)
          have hUcard : 2 * (l + 1) < Usuf.card := by
            dsimp [Usuf]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            simp only [Finset.card_univ, Fintype.card_fin]
            omega
          let Rsuf : (Fin (l + 1) → Fin N) → ℤ := fun pref => R (joinPrefSuf l hlm pref suf)
          have hRsuf_cf : CollisionFree Rsuf := by
            intro pref hnot
            apply hRcf
            intro hinj
            apply hnot
            intro i₁ i₂ heq
            have h1 : joinPrefSuf l hlm pref suf ⟨i₁.1, by omega⟩ =
                joinPrefSuf l hlm pref suf ⟨i₂.1, by omega⟩ := by
              dsimp [joinPrefSuf]
              simp only [i₁.2, i₂.2, ↓reduceDIte]
              exact heq
            exact Fin.ext (Fin.mk.inj (hinj h1))
          have hRsuf_sup : SupportedOn Usuf Rsuf := by
            intro pref ⟨i, hi⟩
            dsimp [Usuf] at hi
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
              Finset.mem_image] at hi
            rcases hi with ⟨j, hj⟩
            apply hRcf
            intro hinj
            have hcoll : joinPrefSuf l hlm pref suf ⟨i.1, by omega⟩ =
                joinPrefSuf l hlm pref suf ⟨l + 1 + j.1, by omega⟩ := by
              dsimp [joinPrefSuf]
              have hnotlt : ¬ (l + 1 + j.1 < l + 1) := by omega
              simp only [i.2, hnotlt, ↓reduceDIte]
              have hsub : (⟨l + 1 + j.1 - (l + 1), by omega⟩ : Fin (m - l)) = j :=
                Fin.ext (by dsimp; omega)
              rw [hsub, hj]
            have heq_idx := Fin.mk.inj (hinj hcoll)
            omega
          have hRsuf_marg : ∀ (q : Fin (l + 1)) (w : Fin l → Fin N),
              tupleMarginal q Rsuf w = 0 := by
            intro q w
            dsimp [tupleMarginal, Rsuf]
            simp_rw [joinPrefSuf_insAt l hlm q _ w suf]
            exact hRmarg ⟨q.1, by omega⟩ q.2 _
          have hspan : InOctetSpan Usuf Rsuf :=
            octet_decomposition l Usuf Rsuf (Nat.le_of_lt hUcard) hRsuf_cf hRsuf_sup hRsuf_marg
          exact lift_octetSpan_with_free_mid hUcard hspan
        let Lfn : (Fin (m - l) → Fin N) → (Fin (l + 1) → Fin N) → Fin N → ℤ :=
          fun suf =>
            if hs : Function.Injective suf then (hSufLift suf hs).choose
            else fun _ _ => 0
        let Δ : (Fin (m + 2) → Fin N) → ℤ :=
          fun t => Lfn (tSuf l hlm t) (tPref l hlm t) (tMid l hlm t)
        have hΔcf : CollisionFree Δ := by
          intro t hnot
          by_contra hne
          dsimp [Δ, Lfn] at hne
          by_cases hs : Function.Injective (tSuf l hlm t)
          · simp only [hs, ↓reduceDIte] at hne
            have hspec := (hSufLift (tSuf l hlm t) hs).choose_spec.1
              (tPref l hlm t) (tMid l hlm t) hne
            rcases hspec with ⟨hpinj, hpinU, hmidU, hpne⟩
            have hnot_img : ∀ x ∈ (Finset.univ : Finset (Fin N)) \
                Finset.univ.image (tSuf l hlm t), ∀ j : Fin (m - l), tSuf l hlm t j ≠ x := by
              intro x hx j hj
              rw [Finset.mem_sdiff] at hx
              exact hx.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
            apply hnot
            intro a b hab
            by_cases ha1 : a.1 < l + 1 <;> by_cases hb1 : b.1 < l + 1
            · have : tPref l hlm t ⟨a.1, ha1⟩ = tPref l hlm t ⟨b.1, hb1⟩ := hab
              exact Fin.ext (Fin.mk.inj (hpinj this))
            · by_cases hb2 : b.1 = l + 1
              · exfalso
                have : tPref l hlm t ⟨a.1, ha1⟩ = tMid l hlm t := by
                  dsimp [tPref, tMid]; rw [← show b = ⟨l + 1, hk⟩ from Fin.ext hb2]; exact hab
                exact hpne ⟨a.1, ha1⟩ this
              · exfalso
                let jb : Fin (m - l) := ⟨b.1 - (l + 2), by omega⟩
                have hjb : tSuf l hlm t jb = t b := by
                  dsimp [tSuf, jb]; congr 1; exact Fin.ext (by dsimp; omega)
                exact hnot_img _ (hpinU ⟨a.1, ha1⟩) jb (hjb.trans hab.symm)
            · by_cases ha2 : a.1 = l + 1
              · exfalso
                have : tPref l hlm t ⟨b.1, hb1⟩ = tMid l hlm t := by
                  dsimp [tPref, tMid]; rw [← show a = ⟨l + 1, hk⟩ from Fin.ext ha2]; exact hab.symm
                exact hpne ⟨b.1, hb1⟩ this
              · exfalso
                let ja : Fin (m - l) := ⟨a.1 - (l + 2), by omega⟩
                have hja : tSuf l hlm t ja = t a := by
                  dsimp [tSuf, ja]; congr 1; exact Fin.ext (by dsimp; omega)
                exact hnot_img _ (hpinU ⟨b.1, hb1⟩) ja (hja.trans hab)
            · by_cases ha2 : a.1 = l + 1 <;> by_cases hb2 : b.1 = l + 1
              · exact Fin.ext (by omega)
              · exfalso
                let jb : Fin (m - l) := ⟨b.1 - (l + 2), by omega⟩
                have hjb : tSuf l hlm t jb = t b := by
                  dsimp [tSuf, jb]; congr 1; exact Fin.ext (by dsimp; omega)
                have hta : t a = tMid l hlm t := congrArg t (Fin.ext ha2)
                exact hnot_img _ hmidU jb (hjb.trans (hab.symm.trans hta))
              · exfalso
                let ja : Fin (m - l) := ⟨a.1 - (l + 2), by omega⟩
                have hja : tSuf l hlm t ja = t a := by
                  dsimp [tSuf, ja]; congr 1; exact Fin.ext (by dsimp; omega)
                have htb : t b = tMid l hlm t := congrArg t (Fin.ext hb2)
                exact hnot_img _ hmidU ja (hja.trans (hab.trans htb))
              · let ja : Fin (m - l) := ⟨a.1 - (l + 2), by omega⟩
                let jb : Fin (m - l) := ⟨b.1 - (l + 2), by omega⟩
                have hja : tSuf l hlm t ja = t a := by
                  dsimp [tSuf, ja]; congr 1; exact Fin.ext (by dsimp; omega)
                have hjb : tSuf l hlm t jb = t b := by
                  dsimp [tSuf, jb]; congr 1; exact Fin.ext (by dsimp; omega)
                have hjab := Fin.mk.inj (hs (hja.trans (hab.trans hjb.symm)))
                exact Fin.ext (by omega)
          · exact False.elim (by simp [hs] at hne)
        refine ⟨B + Δ, fun t ht => by simp [hBcf t ht, hΔcf t ht], ?_⟩
        intro q hqlt u
        change (∑ h : Fin N, (B (insAt q h u) + Δ (insAt q h u))) = prev u
        rw [Finset.sum_add_distrib]
        change tupleMarginal q B u + ∑ h : Fin N, Δ (insAt q h u) = prev u
        by_cases hql : q.1 < l + 1
        · rw [hBmarg q hql u]
          have hΔ0 : (∑ h : Fin N, Δ (insAt q h u)) = 0 := by
            let suf₀ := uSuf l hlm u
            let mid₀ : Fin N := u ⟨l, by omega⟩
            let w₀ : Fin l → Fin N := fun i => u ⟨i.1, by omega⟩
            let q₀ : Fin (l + 1) := ⟨q.1, hql⟩
            have htsuf : ∀ h : Fin N, tSuf l hlm (insAt q h u) = suf₀ := by
              intro h; funext j
              dsimp [tSuf, suf₀, uSuf]
              rw [insAt_val]
              split_ifs
              all_goals first | (exfalso; dsimp at *; omega) |
                (congr 1; exact Fin.ext (by dsimp; omega))
            have htmid : ∀ h : Fin N, tMid l hlm (insAt q h u) = mid₀ := by
              intro h
              dsimp [tMid, mid₀]
              rw [insAt_val]
              split_ifs
              all_goals first | rfl | (exfalso; dsimp at *; omega)
            have htpref : ∀ h : Fin N, tPref l hlm (insAt q h u) = insAt q₀ h w₀ := by
              intro h; funext i
              dsimp [tPref, q₀, w₀]
              simp only [insAt_val]
            dsimp [Δ]
            simp_rw [htsuf, htmid, htpref]
            dsimp [Lfn]
            by_cases hs : Function.Injective suf₀
            · simp only [hs, ↓reduceDIte]
              exact (hSufLift suf₀ hs).choose_spec.2.2 q₀ w₀ mid₀
            · simp [hs]
          rw [hΔ0, add_zero]
        · have hqr : q = r := Fin.ext (by dsimp [r]; omega)
          subst hqr
          have hrv : r.1 = l + 1 := rfl
          have htsuf : ∀ h : Fin N, tSuf l hlm (insAt r h u) = uSuf l hlm u := by
            intro h; funext j
            dsimp [tSuf, uSuf]
            rw [insAt_val]
            split_ifs
            all_goals first | (exfalso; dsimp at *; omega) |
              (congr 1; exact Fin.ext (by dsimp; omega))
          have htmid : ∀ h : Fin N, tMid l hlm (insAt r h u) = h := by
            intro h
            dsimp [tMid, r]
            exact insAt_same r h u
          have htpref : ∀ h : Fin N, tPref l hlm (insAt r h u) = uPref l hlm u := by
            intro h; funext i
            have hi2 : i.1 < l + 1 := i.2
            dsimp [tPref, uPref]
            rw [insAt_val]
            simp only [show i.1 < r.1 from hi2, ↓reduceDIte]
          have hΔR : (∑ h : Fin N, Δ (insAt r h u)) = R u := by
            dsimp [Δ]
            simp_rw [htsuf, htmid, htpref]
            dsimp [Lfn]
            by_cases hs : Function.Injective (uSuf l hlm u)
            · simp only [hs, ↓reduceDIte]
              rw [(hSufLift (uSuf l hlm u) hs).choose_spec.2.1 (uPref l hlm u)]
              rw [joinPrefSuf_uPref_uSuf l hlm u]
            · simp only [hs, ↓reduceDIte, Finset.sum_const_zero]
              symm
              apply hRcf
              intro hu_inj
              apply hs
              intro j₁ j₂ heq
              have : u ⟨l + 1 + j₁.1, by omega⟩ = u ⟨l + 1 + j₂.1, by omega⟩ := heq
              have hmk := Fin.mk.inj (hu_inj this)
              exact Fin.ext (by omega)
          rw [hΔR]
          dsimp [R, tupleMarginal]
          ring
  rcases hstep (m + 2) (le_refl _) with ⟨B, hBcf, hBmarg⟩
  exact ⟨B, hBcf, fun r u => hBmarg r r.2 u⟩

/-- **Universal Hole Tensor Existence**:
For every $d \ge 1$, every $N$ with $2d \le N + 1$, and any chosen initial hole `hInit : Fin N`,
there exists a family of functions `A : (s : ℕ) → (Fin s → Fin N) → ℤ` such that:
- `A 0 _ = 1`,
- `A 1 t = if t 0 = hInit then 1 else 0`,
- `CollisionFree (A s)` for all `s ≤ d`, and
- `tupleMarginal r (A (s + 1)) u = A s u` for all `s + 1 ≤ d`, `r : Fin (s + 1)`, and `u`. -/
theorem exists_universal_hole_tensor (d N : ℕ) (hd : 1 ≤ d) (hN : 2 * d ≤ N + 1)
    (hInit : Fin N) :
    ∃ A : (s : ℕ) → (Fin s → Fin N) → ℤ,
      (∀ t : Fin 0 → Fin N, A 0 t = 1) ∧
      (∀ t : Fin 1 → Fin N, A 1 t = if t 0 = hInit then 1 else 0) ∧
      (∀ s ≤ d, CollisionFree (A s)) ∧
      (∀ s, s + 1 ≤ d → ∀ (r : Fin (s + 1)) (u : Fin s → Fin N),
        tupleMarginal r (A (s + 1)) u = A s u) := by
  have hbuild : ∀ D : ℕ, 1 ≤ D → D ≤ d →
      ∃ A : (s : ℕ) → (Fin s → Fin N) → ℤ,
        (∀ t : Fin 0 → Fin N, A 0 t = 1) ∧
        (∀ t : Fin 1 → Fin N, A 1 t = if t 0 = hInit then 1 else 0) ∧
        (∀ s ≤ D, CollisionFree (A s)) ∧
        (∀ s, s + 1 ≤ D → ∀ (r : Fin (s + 1)) (u : Fin s → Fin N),
          tupleMarginal r (A (s + 1)) u = A s u) := by
    intro D h1D hDd
    induction D with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        let A₀ : (s : ℕ) → (Fin s → Fin N) → ℤ
          | 0 => fun _ => 1
          | 1 => fun t => if t 0 = hInit then 1 else 0
          | _ + 2 => fun _ => 0
        refine ⟨A₀, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
        · intro s hs
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
          · intro t hnot
            exfalso; apply hnot; intro i; exact i.elim0
          · intro t hnot
            exfalso; apply hnot; intro i₁ i₂ _; exact Fin.ext (by omega)
        · intro s hs r u
          have hs0 : s = 0 := by omega
          subst hs0
          have hr0 : r = 0 := Fin.ext (by omega)
          subst hr0
          dsimp [tupleMarginal, A₀]
          simp
      · have h1m : 1 ≤ m := by omega
        rcases ih h1m (by omega) with ⟨A_prev, hA0, hA1, hAcf, hAmarg⟩
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hNm' : 2 * (m' + 1) + 1 ≤ N := by omega
        have hcompat : ∀ q₁ q₂ : Fin (m' + 1), ∀ w : Fin m' → Fin N,
            tupleMarginal q₁ (A_prev (m' + 1)) w = tupleMarginal q₂ (A_prev (m' + 1)) w := by
          intro q₁ q₂ w
          by_cases hm'0 : m' = 0
          · subst hm'0
            have hq : q₁ = q₂ := Fin.ext (by omega)
            rw [hq]
          · rw [hAmarg m' (le_refl _) q₁ w, hAmarg m' (le_refl _) q₂ w]
        rcases extend_tensor_level hNm' (A_prev (m' + 1)) (hAcf (m' + 1) (le_refl _)) hcompat with
          ⟨next, hnext_cf, hnext_marg⟩
        let A_new : (s : ℕ) → (Fin s → Fin N) → ℤ :=
          fun s =>
            if hs : s = m' + 2 then
              fun t => next (fun i => t (Fin.cast hs.symm i))
            else
              A_prev s
        refine ⟨A_new, ?_, ?_, ?_, ?_⟩
        · intro t; exact hA0 t
        · intro t; exact hA1 t
        · intro s hs
          dsimp [A_new]
          by_cases hseq : s = m' + 2
          · subst hseq; simp [hnext_cf]
          · simp only [hseq, ↓reduceDIte]; exact hAcf s (by omega)
        · intro s hs r u
          by_cases hseq : s = m' + 1
          · subst hseq
            have hne1 : ¬ (m' + 1 = m' + 2) := by omega
            dsimp [A_new]
            simp only [hne1, ↓reduceDIte]
            exact hnext_marg r u
          · have hsle : s + 1 ≤ m' + 1 := by omega
            have hne1 : ¬ (s + 1 = m' + 2) := by omega
            have hne2 : ¬ (s = m' + 2) := by omega
            dsimp [A_new]
            simp only [hne1, hne2, ↓reduceDIte]
            exact hAmarg s hsle r u
  exact hbuild d hd (le_refl d)

/-! ### Part 3: Support-based $\neg\mathcal{PHP}$ linear designs over arbitrary commutative rings -/

private lemma strictMono_eq_of_image_eq {α : Type} [LinearOrder α] {s : ℕ}
    {f₁ f₂ : Fin s → α} (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (himg : Finset.univ.image f₁ = Finset.univ.image f₂) :
    f₁ = f₂ := by
  have hcount : ∀ {f : Fin s → α}, StrictMono f → ∀ k : Fin s,
      ((Finset.univ.image f).filter (fun y => y < f k)).card = k.1 := by
    intro f hf k
    have heq : (Finset.univ.image f).filter (fun y => y < f k) =
        (Finset.univ.filter (fun j : Fin s => j < k)).image f := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hlt⟩
        exact ⟨j, hf.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j, hlt, rfl⟩
        exact ⟨⟨j, rfl⟩, hf hlt⟩
    rw [heq, Finset.card_image_of_injective _ hf.injective]
    have hcard : (Finset.univ.filter (fun j : Fin s => j < k)).card = (Finset.Iio k).card := by
      congr 1; ext j; simp
    rw [hcard]
    simp
  funext k
  have hmem : f₁ k ∈ Finset.univ.image f₂ := by
    rw [← himg]; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  rcases Finset.mem_image.mp hmem with ⟨k', _, hk'⟩
  have hc1 := hcount hf₁ k
  have hc2 := hcount hf₂ k'
  rw [himg, ← hk'] at hc1
  have hkk' : k = k' := Fin.ext (hc1.symm.trans hc2)
  rw [← hk', hkk']

/-- Partial injective matching predicate on `S ⊆ Fin M × Fin N`. -/
def IsPartialMatching {M N : ℕ} (S : Finset (Fin M × Fin N)) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a.2 = b.2) ∧
  (∀ a ∈ S, ∀ b ∈ S, a.2 = b.2 → a.1 = b.1)

private lemma card_dom_eq_card_of_isPartialMatching {M N : ℕ} {S : Finset (Fin M × Fin N)}
    (hS : IsPartialMatching S) : (S.image Prod.fst).card = S.card := by
  refine Finset.card_image_of_injOn ?_
  intro a ha b hb heq
  exact Prod.ext heq (hS.1 a ha b hb heq)

private noncomputable def holeTupleOf {M N : ℕ} (S : Finset (Fin M × Fin N)) :
    Fin (S.image Prod.fst).card → Fin N :=
  fun k =>
    let p := (S.image Prod.fst).orderEmbOfFin rfl k
    have hp : p ∈ S.image Prod.fst := (S.image Prod.fst).orderEmbOfFin_mem rfl k
    (Finset.mem_image.mp hp).choose.2

private lemma holeTupleOf_spec {M N : ℕ} {S : Finset (Fin M × Fin N)}
    (hS : IsPartialMatching S) {k : Fin (S.image Prod.fst).card}
    {i : Fin M} {j : Fin N} (hij : (i, j) ∈ S)
    (hk : (S.image Prod.fst).orderEmbOfFin rfl k = i) :
    holeTupleOf S k = j := by
  dsimp [holeTupleOf]
  set p := (S.image Prod.fst).orderEmbOfFin rfl k
  have hp : p ∈ S.image Prod.fst := (S.image Prod.fst).orderEmbOfFin_mem rfl k
  have hspec := (Finset.mem_image.mp hp).choose_spec
  exact hS.1 _ hspec.1 (i, j) hij (hspec.2.trans hk)

private noncomputable def evalSupportFin {M N : ℕ}
    (A : (s : ℕ) → (Fin s → Fin N) → ℤ) (d : ℕ) (S : Finset (Fin M × Fin N)) : ℤ :=
  if IsPartialMatching S ∧ S.card ≤ d then
    A (S.image Prod.fst).card (holeTupleOf S)
  else
    0

private lemma apply_A_cast {N : ℕ} (A : (s : ℕ) → (Fin s → Fin N) → ℤ)
    {s₁ s₂ : ℕ} (hs : s₁ = s₂) (f₁ : Fin s₁ → Fin N) (f₂ : Fin s₂ → Fin N)
    (hf : ∀ q : Fin s₁, f₁ q = f₂ (Fin.cast hs q)) :
    A s₁ f₁ = A s₂ f₂ := by
  subst hs
  congr 1
  funext q
  exact hf q

private lemma evalSupportFin_empty {M N : ℕ}
    {A : (s : ℕ) → (Fin s → Fin N) → ℤ} (hA0 : ∀ t, A 0 t = 1) (d : ℕ) :
    evalSupportFin (M := M) A d ∅ = 1 := by
  have hpm : IsPartialMatching (∅ : Finset (Fin M × Fin N)) := ⟨by simp, by simp⟩
  have hle : (∅ : Finset (Fin M × Fin N)).card ≤ d := Nat.zero_le d
  unfold evalSupportFin
  simp only [hpm, hle, and_self, ↓reduceIte]
  exact hA0 _

private lemma evalSupportFin_singleton {M N : ℕ}
    {A : (s : ℕ) → (Fin s → Fin N) → ℤ} {hInit : Fin N}
    (hA1 : ∀ t, A 1 t = if t 0 = hInit then 1 else 0)
    {d : ℕ} (hd : 1 ≤ d) (i : Fin M) (j : Fin N) :
    evalSupportFin A d {(i, j)} = if j = hInit then 1 else 0 := by
  let S : Finset (Fin M × Fin N) := {(i, j)}
  have hpm : IsPartialMatching S := by
    refine ⟨?_, ?_⟩ <;> intro a ha b hb _ <;> simp_all [S]
  have hcard : S.card ≤ d := by simp [S, hd]
  have hdom : S.image Prod.fst = {i} := by simp [S]
  have hdom_card : (S.image Prod.fst).card = 1 := by rw [hdom]; exact Finset.card_singleton i
  have hh : ∀ q : Fin (S.image Prod.fst).card,
      holeTupleOf S q = (fun _ : Fin 1 => j) (Fin.cast hdom_card q) := by
    intro q
    dsimp
    apply holeTupleOf_spec hpm (Finset.mem_singleton_self (i, j))
    have hmem := (S.image Prod.fst).orderEmbOfFin_mem rfl q
    exact Finset.mem_singleton.mp (hdom ▸ hmem)
  change evalSupportFin A d S = _
  unfold evalSupportFin
  simp only [hpm, hcard, and_self, ↓reduceIte]
  rw [apply_A_cast A hdom_card (holeTupleOf S) (fun _ => j) hh]
  exact hA1 (fun _ => j)

private lemma evalSupportFin_pigeon_collision {M N : ℕ}
    (A : (s : ℕ) → (Fin s → Fin N) → ℤ) (d : ℕ)
    {S : Finset (Fin M × Fin N)} {i₁ i₂ : Fin M} {j : Fin N}
    (hne : i₁ ≠ i₂) (h1 : (i₁, j) ∈ S) (h2 : (i₂, j) ∈ S) :
    evalSupportFin A d S = 0 := by
  have hnot : ¬ IsPartialMatching S := fun hpm =>
    hne (hpm.2 (i₁, j) h1 (i₂, j) h2 rfl)
  unfold evalSupportFin
  simp [hnot]

private lemma evalSupportFin_hole_collision {M N : ℕ}
    (A : (s : ℕ) → (Fin s → Fin N) → ℤ) (d : ℕ)
    {S : Finset (Fin M × Fin N)} {i : Fin M} {j₁ j₂ : Fin N}
    (hne : j₁ ≠ j₂) (h1 : (i, j₁) ∈ S) (h2 : (i, j₂) ∈ S) :
    evalSupportFin A d S = 0 := by
  have hnot : ¬ IsPartialMatching S := fun hpm =>
    hne (hpm.1 (i, j₁) h1 (i, j₂) h2 rfl)
  unfold evalSupportFin
  simp [hnot]

private lemma evalSupportFin_sum_insert {M N d : ℕ}
    {A : (s : ℕ) → (Fin s → Fin N) → ℤ}
    (hAcf : ∀ s ≤ d, CollisionFree (A s))
    (hAmarg : ∀ s, s + 1 ≤ d → ∀ (r : Fin (s + 1)) (u : Fin s → Fin N),
      tupleMarginal r (A (s + 1)) u = A s u)
    (S : Finset (Fin M × Fin N)) (hcard : S.card + 1 ≤ d) (i : Fin M) :
    (∑ j : Fin N, evalSupportFin A d (insert (i, j) S)) = evalSupportFin A d S := by
  by_cases hpm : IsPartialMatching S
  · by_cases hi : i ∈ S.image Prod.fst
    · rcases Finset.mem_image.mp hi with ⟨⟨i', j₀⟩, hj₀S, rfl⟩
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.insert_eq_of_mem hj₀S]
      · intro j _ hne
        exact evalSupportFin_hole_collision A d hne
          (Finset.mem_insert_self (i', j) S)
          (Finset.mem_insert_of_mem hj₀S)
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
    · let D := S.image Prod.fst
      let s := D.card
      have hs_eq : s = S.card := card_dom_eq_card_of_isPartialMatching hpm
      have hsd : s + 1 ≤ d := by omega
      let D' := insert i D
      have hD'card : D'.card = s + 1 := Finset.card_insert_of_notMem hi
      let e₁ : Fin s ↪o Fin M := D.orderEmbOfFin rfl
      let e₂ : Fin (s + 1) ↪o Fin M := D'.orderEmbOfFin hD'card
      have hi_mem : i ∈ Finset.univ.image e₂ := by
        have hrange : Finset.univ.image e₂ = D' := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          rw [← Set.mem_range, Finset.range_orderEmbOfFin D' hD'card, Finset.mem_coe]
        rw [hrange]
        exact Finset.mem_insert_self i D
      rcases Finset.mem_image.mp hi_mem with ⟨r, _, her⟩
      have he₂_succ : ∀ k : Fin s, e₂ (r.succAbove k) = e₁ k := by
        have hsm₁ : StrictMono e₁ := e₁.strictMono
        have hsm₂ : StrictMono (fun k : Fin s => e₂ (r.succAbove k)) :=
          e₂.strictMono.comp (Fin.strictMono_succAbove r)
        have himg_eq : Finset.univ.image (fun k : Fin s => e₂ (r.succAbove k)) =
            Finset.univ.image e₁ := by
          have hr₁ : Finset.univ.image e₁ = D := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            rw [← Set.mem_range, Finset.range_orderEmbOfFin D rfl, Finset.mem_coe]
          have hr₂ : Finset.univ.image e₂ = D' := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            rw [← Set.mem_range, Finset.range_orderEmbOfFin D' hD'card, Finset.mem_coe]
          rw [hr₁]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, rfl⟩
            have hxD' : e₂ (r.succAbove k) ∈ D' := by
              rw [← hr₂]; exact Finset.mem_image.mpr ⟨r.succAbove k, Finset.mem_univ _, rfl⟩
            rcases Finset.mem_insert.mp hxD' with hxi | hxD
            · exfalso
              have := e₂.injective (hxi.trans her.symm)
              exact Fin.succAbove_ne r k this
            · exact hxD
          · intro hxD
            have hxD' : x ∈ Finset.univ.image e₂ := by
              rw [hr₂]; exact Finset.mem_insert_of_mem hxD
            rcases Finset.mem_image.mp hxD' with ⟨q, _, hxq⟩
            have hqr : q ≠ r := fun h => by
              subst h
              rw [her] at hxq
              exact hi (hxq ▸ hxD)
            rcases Fin.exists_succAbove_eq hqr with ⟨k, hk⟩
            exact ⟨k, hk ▸ hxq⟩
        exact congrFun (strictMono_eq_of_image_eq hsm₂ hsm₁ himg_eq)
      have hterm : ∀ j : Fin N,
          evalSupportFin A d (insert (i, j) S) =
            A (s + 1) (insAt r j (holeTupleOf S)) := by
        intro j
        by_cases hj : ∃ p ∈ S, p.2 = j
        · rcases hj with ⟨⟨i₀, j₀⟩, hpS, rfl⟩
          have hi_ne : i ≠ i₀ := fun h => by
            subst h
            exact hi (Finset.mem_image.mpr ⟨(i, j₀), hpS, rfl⟩)
          have hlhs : evalSupportFin A d (insert (i, j₀) S) = 0 :=
            evalSupportFin_pigeon_collision A d hi_ne
              (Finset.mem_insert_self (i, j₀) S)
              (Finset.mem_insert_of_mem hpS)
          rw [hlhs]
          symm
          apply hAcf (s + 1) hsd
          intro hinj
          have hi₀D : i₀ ∈ Finset.univ.image e₁ := by
            have hr₁ : Finset.univ.image e₁ = D := by
              ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              rw [← Set.mem_range, Finset.range_orderEmbOfFin D rfl, Finset.mem_coe]
            rw [hr₁]
            exact Finset.mem_image.mpr ⟨(i₀, j₀), hpS, rfl⟩
          rcases Finset.mem_image.mp hi₀D with ⟨k, _, hek⟩
          have hhk : holeTupleOf S k = j₀ := holeTupleOf_spec hpm hpS hek
          have hcoll : insAt r j₀ (holeTupleOf S) r =
              insAt r j₀ (holeTupleOf S) (r.succAbove k) := by
            simp [hhk]
          exact Fin.succAbove_ne r k (hinj hcoll).symm
        · have hj_all : ∀ p ∈ S, p.2 ≠ j := fun p hp h => hj ⟨p, hp, h⟩
          have hpm_j : IsPartialMatching (insert (i, j) S) := by
            refine ⟨?_, ?_⟩
            · intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with rfl | haS <;>
                rcases Finset.mem_insert.mp hb with rfl | hbS
              · rfl
              · exfalso; exact hi (Finset.mem_image.mpr ⟨b, hbS, hab.symm⟩)
              · exfalso; exact hi (Finset.mem_image.mpr ⟨a, haS, hab⟩)
              · exact hpm.1 a haS b hbS hab
            · intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with rfl | haS <;>
                rcases Finset.mem_insert.mp hb with rfl | hbS
              · rfl
              · exfalso; exact hj_all b hbS hab.symm
              · exfalso; exact hj_all a haS hab
              · exact hpm.2 a haS b hbS hab
          have hnotMem : (i, j) ∉ S := fun hmem => hj_all (i, j) hmem rfl
          have hcard_j : (insert (i, j) S).card ≤ d := by
            rw [Finset.card_insert_of_notMem hnotMem]; omega
          let Sj := insert (i, j) S
          change evalSupportFin A d Sj = _
          unfold evalSupportFin
          simp only [show IsPartialMatching Sj from hpm_j, show Sj.card ≤ d from hcard_j,
            and_self, ↓reduceIte]
          set DomJ := Sj.image Prod.fst
          have hdom_j : DomJ = D' := by
            dsimp [DomJ, Sj, D', D]; rw [Finset.image_insert]
          have hsc : DomJ.card = s + 1 := by
            rw [hdom_j, hD'card]
          have htuple : ∀ q : Fin DomJ.card,
              holeTupleOf Sj q = insAt r j (holeTupleOf S) (Fin.cast hsc q) := by
            intro q
            have he_eq : DomJ.orderEmbOfFin rfl q = e₂ (Fin.cast hsc q) := by
              have hsmL : StrictMono (fun q' : Fin (s + 1) =>
                  DomJ.orderEmbOfFin rfl (Fin.cast hsc.symm q')) :=
                (DomJ.orderEmbOfFin rfl).strictMono.comp (fun _ _ hab => hab)
              have himgL : Finset.univ.image (fun q' : Fin (s + 1) =>
                  DomJ.orderEmbOfFin rfl (Fin.cast hsc.symm q')) =
                  Finset.univ.image e₂ := by
                have h1 : Finset.univ.image e₂ = D' := by
                  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                  rw [← Set.mem_range, Finset.range_orderEmbOfFin D' hD'card, Finset.mem_coe]
                rw [h1, ← hdom_j]
                ext x
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨q', rfl⟩
                  exact DomJ.orderEmbOfFin_mem rfl _
                · intro hx
                  have hxr : x ∈ Set.range (DomJ.orderEmbOfFin rfl) := by
                    rw [Finset.range_orderEmbOfFin]; exact hx
                  rcases hxr with ⟨q₀, rfl⟩
                  exact ⟨Fin.cast hsc q₀, by simp⟩
              have hfun := congrFun (strictMono_eq_of_image_eq hsmL e₂.strictMono himgL)
                (Fin.cast hsc q)
              simpa using hfun
            rcases eq_or_succAbove r (Fin.cast hsc q) with hqr | ⟨k, hqk⟩
            · rw [hqr, insAt_same]
              apply holeTupleOf_spec hpm_j (Finset.mem_insert_self (i, j) S)
              rw [he_eq, hqr, her]
            · rw [hqk, insAt_succAbove]
              have hp_mem : (e₁ k, holeTupleOf S k) ∈ S := by
                dsimp [holeTupleOf]
                set pk := (S.image Prod.fst).orderEmbOfFin rfl k
                have hpk : pk ∈ S.image Prod.fst := (S.image Prod.fst).orderEmbOfFin_mem rfl k
                have hsp := (Finset.mem_image.mp hpk).choose_spec
                have hest : (Finset.mem_image.mp hpk).choose =
                    (e₁ k, (Finset.mem_image.mp hpk).choose.2) :=
                  Prod.ext hsp.2 rfl
                rw [← hest]
                exact hsp.1
              apply holeTupleOf_spec hpm_j (Finset.mem_insert_of_mem hp_mem)
              rw [he_eq, hqk, he₂_succ k]
          exact apply_A_cast A hsc (holeTupleOf Sj) (insAt r j (holeTupleOf S)) htuple
      simp_rw [hterm]
      change tupleMarginal r (A (s + 1)) (holeTupleOf S) = evalSupportFin A d S
      rw [hAmarg s hsd r (holeTupleOf S)]
      have hScard : S.card ≤ d := by omega
      unfold evalSupportFin
      simp only [hpm, hScard, and_self, ↓reduceIte]
      rfl
  · have h0 : ∀ j : Fin N, evalSupportFin A d (insert (i, j) S) = 0 := by
      intro j
      have hnot_j : ¬ IsPartialMatching (insert (i, j) S) := by
        intro hpm_j
        apply hpm
        exact ⟨fun a ha b hb => hpm_j.1 a (Finset.mem_insert_of_mem ha) b
            (Finset.mem_insert_of_mem hb),
          fun a ha b hb => hpm_j.2 a (Finset.mem_insert_of_mem ha) b
            (Finset.mem_insert_of_mem hb)⟩
      unfold evalSupportFin
      simp [hnot_j]
    simp_rw [h0]
    rw [Finset.sum_const_zero]
    unfold evalSupportFin
    simp [hpm]

private lemma finsupp_support_add_nat {V : Type} (m₁ m₂ : V →₀ ℕ) :
    (m₁ + m₂).support = m₁.support ∪ m₂.support := by
  ext v
  simp only [Finsupp.mem_support_iff, Finset.mem_union, Finsupp.coe_add, Pi.add_apply]
  omega

private lemma finsupp_support_single_pos {V : Type} (v : V) {k : ℕ} (hk : k ≠ 0) :
    (Finsupp.single v k).support = {v} := by
  ext w
  by_cases h : w = v
  · subst h; simp [hk]
  · simp [h]

private lemma support_card_le_sum {V : Type} (m : V →₀ ℕ) :
    m.support.card ≤ m.sum (fun _ e => e) := by
  rw [Finsupp.sum]
  calc m.support.card = ∑ _v ∈ m.support, 1 := by simp
    _ ≤ ∑ v ∈ m.support, m v := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        have hne : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
        omega

private noncomputable def linearMapOfSupportFin (R : Type) [CommRing R] {M N : ℕ}
    (A : (s : ℕ) → (Fin s → Fin N) → ℤ) (d : ℕ) :
    MvPolynomial (Fin M × Fin N) R →ₗ[R] R where
  toFun g := ∑ m ∈ g.support, g.coeff m * (evalSupportFin A d m.support : R)
  map_add' g₁ g₂ := by
    let S := g₁.support ∪ g₂.support
    have h12 : (∑ m ∈ (g₁ + g₂).support, (g₁ + g₂).coeff m * (evalSupportFin A d m.support : R)) =
        ∑ m ∈ S, (g₁ + g₂).coeff m * (evalSupportFin A d m.support : R) :=
      Finset.sum_subset MvPolynomial.support_add (fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])
    have h1 : (∑ m ∈ g₁.support, g₁.coeff m * (evalSupportFin A d m.support : R)) =
        ∑ m ∈ S, g₁.coeff m * (evalSupportFin A d m.support : R) :=
      Finset.sum_subset Finset.subset_union_left (fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])
    have h2 : (∑ m ∈ g₂.support, g₂.coeff m * (evalSupportFin A d m.support : R)) =
        ∑ m ∈ S, g₂.coeff m * (evalSupportFin A d m.support : R) :=
      Finset.sum_subset Finset.subset_union_right (fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])
    rw [h12, h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have hc : (g₁ + g₂).coeff m = g₁.coeff m + g₂.coeff m := by
      simp
    rw [hc, add_mul]
  map_smul' r g := by
    have hs : (∑ m ∈ (r • g).support, (r • g).coeff m * (evalSupportFin A d m.support : R)) =
        ∑ m ∈ g.support, (r • g).coeff m * (evalSupportFin A d m.support : R) :=
      Finset.sum_subset MvPolynomial.support_smul (fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])
    show (∑ m ∈ (r • g).support, (r • g).coeff m * (evalSupportFin A d m.support : R)) =
      r * ∑ m ∈ g.support, g.coeff m * (evalSupportFin A d m.support : R)
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private lemma linearMapOfSupportFin_monomial (R : Type) [CommRing R] {M N : ℕ}
    (A : (s : ℕ) → (Fin s → Fin N) → ℤ) (d : ℕ)
    (m : (Fin M × Fin N) →₀ ℕ) (c : R) :
    linearMapOfSupportFin R A d (MvPolynomial.monomial m c) =
      c * (evalSupportFin A d m.support : R) := by
  dsimp [linearMapOfSupportFin]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial]
    simp [hc]

private lemma totalDegree_totality_mul_ge {R : Type} [CommRing R] {M N : ℕ}
    (hInit : Fin N) (i : Fin M) {g : MvPolynomial (Fin M × Fin N) R} (hg : g ≠ 0) :
    g.totalDegree + 1 ≤ ((1 - ∑ j : Fin N, MvPolynomial.X (i, j)) * g).totalDegree := by
  have hsupp_ne : g.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hg
    ext m
    by_contra hne
    have : m ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
    rw [hemp] at this
    exact Finset.notMem_empty m this
  let degOf : ((Fin M × Fin N) →₀ ℕ) → ℕ := fun m => m.sum (fun _ e => e)
  have hmax_deg : ∃ m ∈ g.support, degOf m = g.totalDegree := by
    rcases Finset.exists_max_image g.support degOf hsupp_ne with ⟨m, hm, hmax⟩
    refine ⟨m, hm, le_antisymm (MvPolynomial.le_totalDegree hm) ?_⟩
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le (fun m' hm' => hmax m' hm')
  let Top := g.support.filter (fun m => degOf m = g.totalDegree)
  have hTop_ne : Top.Nonempty := by
    rcases hmax_deg with ⟨m, hm, hdm⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hdm⟩⟩
  rcases Finset.exists_max_image Top (fun m => m (i, hInit)) hTop_ne with ⟨m₀, hm₀Top, hmax_exp⟩
  rcases Finset.mem_filter.mp hm₀Top with ⟨hm₀_supp, hm₀_deg⟩
  let m' := Finsupp.single (i, hInit) 1 + m₀
  have hm'_deg : degOf m' = g.totalDegree + 1 := by
    dsimp [degOf] at hm₀_deg
    dsimp [degOf, m']
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      hm₀_deg]
    omega
  have hg_coeff_m' : g.coeff m' = 0 := by
    by_contra hne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    change degOf m' ≤ g.totalDegree at hle
    omega
  have hX_coeff : ∀ j : Fin N,
      (MvPolynomial.X (i, j) * g).coeff m' = if j = hInit then g.coeff m₀ else 0 := by
    intro j
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
    by_cases hj : j = hInit
    · subst hj
      have hle : Finsupp.single (i, j) 1 ≤ m' := by
        intro v
        change (Finsupp.single (i, j) 1) v ≤ (Finsupp.single (i, j) 1) v + m₀ v
        omega
      have hsub : m' - Finsupp.single (i, j) 1 = m₀ := by
        ext v; dsimp [m']; simp
      simp [hle, hsub]
    · simp only [hj, ↓reduceIte]
      split_ifs with hle
      · rw [one_mul]
        let m'' := m' - Finsupp.single (i, j) 1
        have hadd : Finsupp.single (i, j) 1 + m'' = m' := by
          ext v
          simp only [m'', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
          exact Nat.add_sub_cancel' (hle v)
        have hm''_deg : degOf m'' = g.totalDegree := by
          have : degOf (Finsupp.single (i, j) 1 + m'') = degOf m' := congrArg degOf hadd
          dsimp [degOf] at this hm'_deg ⊢
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl] at this
          omega
        have hm''_exp : m'' (i, hInit) = m₀ (i, hInit) + 1 := by
          have h1 : ((Finsupp.single (i, j) 1 + m'' : (Fin M × Fin N) →₀ ℕ)) (i, hInit) =
              m' (i, hInit) :=
            congrArg (fun f : (Fin M × Fin N) →₀ ℕ => f (i, hInit)) hadd
          have hne_pair : (i, j) ≠ (i, hInit) := fun h => hj (Prod.mk.inj h).2
          change (Finsupp.single (i, j) 1) (i, hInit) + m'' (i, hInit) =
            (Finsupp.single (i, hInit) 1) (i, hInit) + m₀ (i, hInit) at h1
          simp [hne_pair] at h1
          omega
        by_contra hcoeff_ne
        have hm''_Top : m'' ∈ Top :=
          Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hcoeff_ne, hm''_deg⟩
        have hle_exp := hmax_exp m'' hm''_Top
        omega
      · rfl
  have hprod_coeff : ((1 - ∑ j : Fin N, MvPolynomial.X (i, j)) * g).coeff m' = - g.coeff m₀ := by
    change MvPolynomial.lcoeff R m' ((1 - ∑ j : Fin N, MvPolynomial.X (i, j)) * g) = - g.coeff m₀
    rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum]
    change g.coeff m' - ∑ x : Fin N, (MvPolynomial.X (i, x) * g).coeff m' = - g.coeff m₀
    rw [hg_coeff_m', zero_sub, neg_inj]
    simp_rw [hX_coeff]
    simp
  have hprod_ne : ((1 - ∑ j : Fin N, MvPolynomial.X (i, j)) * g).coeff m' ≠ 0 := by
    rw [hprod_coeff, neg_ne_zero]
    exact MvPolynomial.mem_support_iff.mp hm₀_supp
  have hle_tot := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hprod_ne)
  change degOf m' ≤ _ at hle_tot
  omega

/-- **Constructive $\neg\mathcal{PHP}$ Linear Design over Any Commutative Ring**:
For every commutative ring `R`, finite types `P` and `H`, $d \ge 1$ with $2d \le |H| + 1$,
and chosen hole `hInit : H`, there exists an `R`-linear functional
`L : MvPolynomial (P × H) R →ₗ[R] R` satisfying `L 1 = 1`, `L (X (i, j)) = δ_{j, hInit}`, and
vanishing on all degree-$\le d$ multiples of the $\neg\mathcal{PHP}_{P, H}$ axioms. -/
theorem exists_octet_linearMap (R : Type) [CommRing R] (P H : Type) [Fintype P] [Fintype H]
    (d : ℕ) (hd : 1 ≤ d) (hH : 2 * d ≤ Fintype.card H + 1) (hInit : H) :
    ∃ L : MvPolynomial (P × H) R →ₗ[R] R,
      L 1 = 1 ∧
      (∀ (i : P) (j : H), L (MvPolynomial.X (i, j)) = if j = hInit then 1 else 0) ∧
      (∀ (i₁ i₂ : P) (j : H), i₁ ≠ i₂ → ∀ g : MvPolynomial (P × H) R,
        L ((MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j)) * g) = 0) ∧
      (∀ (i : P) (j₁ j₂ : H), j₁ ≠ j₂ → ∀ g : MvPolynomial (P × H) R,
        L ((MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂)) * g) = 0) ∧
      (∀ (v : P × H) (g : MvPolynomial (P × H) R),
        L ((MvPolynomial.X v ^ 2 - MvPolynomial.X v) * g) = 0) ∧
      (∀ (i : P) (g : MvPolynomial (P × H) R),
        ((1 - ∑ j : H, MvPolynomial.X (i, j)) * g).totalDegree ≤ d →
        L ((1 - ∑ j : H, MvPolynomial.X (i, j)) * g) = 0) := by
  let M := Fintype.card P
  let N := Fintype.card H
  let eP : P ≃ Fin M := Fintype.equivFin P
  let eH : H ≃ Fin N := Fintype.equivFin H
  let ePH : P × H ≃ Fin M × Fin N := eP.prodCongr eH
  rcases exists_universal_hole_tensor d N hd hH (eH hInit) with ⟨A, hA0, hA1, hAcf, hAmarg⟩
  let L₀ : MvPolynomial (Fin M × Fin N) R →ₗ[R] R := linearMapOfSupportFin R A d
  let ren : MvPolynomial (P × H) R ≃ₐ[R] MvPolynomial (Fin M × Fin N) R :=
    MvPolynomial.renameEquiv R ePH
  let L : MvPolynomial (P × H) R →ₗ[R] R := L₀.comp ren.toAlgHom.toLinearMap
  have hL₀_one : L₀ 1 = 1 := by
    change L₀ (MvPolynomial.monomial 0 1) = 1
    rw [linearMapOfSupportFin_monomial, Finsupp.support_zero, evalSupportFin_empty hA0]
    simp
  have hL₀_X : ∀ (i : Fin M) (j : Fin N),
      L₀ (MvPolynomial.X (i, j)) = if j = eH hInit then 1 else 0 := by
    intro i j
    rw [MvPolynomial.X, linearMapOfSupportFin_monomial, one_mul,
      finsupp_support_single_pos (i, j) one_ne_zero, evalSupportFin_singleton hA1 hd i j]
    split_ifs <;> simp
  have hL₀_pcoll : ∀ (i₁ i₂ : Fin M) (j : Fin N), i₁ ≠ i₂ →
      ∀ g : MvPolynomial (Fin M × Fin N) R,
        L₀ ((MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j)) * g) = 0 := by
    intro i₁ i₂ j hne g
    induction g using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, one_mul, linearMapOfSupportFin_monomial]
      have hm1 : (i₁, j) ∈ (Finsupp.single (i₁, j) 1 + Finsupp.single (i₂, j) 1 + m).support := by
        simp [finsupp_support_add_nat]
      have hm2 : (i₂, j) ∈ (Finsupp.single (i₁, j) 1 + Finsupp.single (i₂, j) 1 + m).support := by
        simp [finsupp_support_add_nat]
      rw [evalSupportFin_pigeon_collision A d hne hm1 hm2]
      simp
    | add p q ihp ihq =>
      rw [mul_add, map_add, ihp, ihq, add_zero]
  have hL₀_hcoll : ∀ (i : Fin M) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
      ∀ g : MvPolynomial (Fin M × Fin N) R,
        L₀ ((MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂)) * g) = 0 := by
    intro i j₁ j₂ hne g
    induction g using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, one_mul, linearMapOfSupportFin_monomial]
      have hm1 : (i, j₁) ∈ (Finsupp.single (i, j₁) 1 + Finsupp.single (i, j₂) 1 + m).support := by
        simp [finsupp_support_add_nat]
      have hm2 : (i, j₂) ∈ (Finsupp.single (i, j₁) 1 + Finsupp.single (i, j₂) 1 + m).support := by
        simp [finsupp_support_add_nat]
      rw [evalSupportFin_hole_collision A d hne hm1 hm2]
      simp
    | add p q ihp ihq =>
      rw [mul_add, map_add, ihp, ihq, add_zero]
  have hL₀_bool : ∀ (v : Fin M × Fin N) (g : MvPolynomial (Fin M × Fin N) R),
      L₀ ((MvPolynomial.X v ^ 2 - MvPolynomial.X v) * g) = 0 := by
    intro v g
    induction g using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [sub_mul, sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
        map_sub, linearMapOfSupportFin_monomial, linearMapOfSupportFin_monomial]
      have hsup : (Finsupp.single v 1 + Finsupp.single v 1 + m).support =
          (Finsupp.single v 1 + m).support := by
        ext w
        simp [finsupp_support_add_nat]
      rw [hsup, sub_self]
    | add p q ihp ihq =>
      rw [mul_add, map_add, ihp, ihq, add_zero]
  have hL₀_tot_mon : ∀ (i : Fin M) (m : (Fin M × Fin N) →₀ ℕ) (c : R),
      m.support.card + 1 ≤ d →
      L₀ ((1 - ∑ j : Fin N, MvPolynomial.X (i, j)) * MvPolynomial.monomial m c) = 0 := by
    intro i m c hmc
    rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, linearMapOfSupportFin_monomial]
    have hterm : ∀ j : Fin N,
        L₀ (MvPolynomial.X (i, j) * MvPolynomial.monomial m c) =
          c * (evalSupportFin A d (insert (i, j) m.support) : R) := by
      intro j
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        linearMapOfSupportFin_monomial]
      have hsup : (Finsupp.single (i, j) 1 + m).support = insert (i, j) m.support := by
        ext w
        simp [finsupp_support_add_nat]
      rw [hsup]
    simp_rw [hterm, ← Finset.mul_sum, ← Int.cast_sum,
      evalSupportFin_sum_insert hAcf hAmarg m.support hmc i, sub_self]
  have hL₀_tot : ∀ (i : Fin M) (g : MvPolynomial (Fin M × Fin N) R),
      ((1 - ∑ j : Fin N, MvPolynomial.X (i, j)) * g).totalDegree ≤ d →
      L₀ ((1 - ∑ j : Fin N, MvPolynomial.X (i, j)) * g) = 0 := by
    intro i g hdeg
    by_cases hg0 : g = 0
    · subst hg0; simp
    · have hg_deg : g.totalDegree + 1 ≤ d :=
        (totalDegree_totality_mul_ge (eH hInit) i hg0).trans hdeg
      rw [g.as_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero (fun m hm => ?_)
      refine hL₀_tot_mon i m (g.coeff m) ?_
      have hm_le : m.sum (fun _ e => e) ≤ g.totalDegree := MvPolynomial.le_totalDegree hm
      have hsc_le : m.support.card ≤ m.sum (fun _ e => e) := support_card_le_sum m
      omega
  have hePH : ∀ (a : P) (b : H), ePH (a, b) = (eP a, eH b) := fun _ _ => rfl
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [L]; simpa using hL₀_one
  · intro i j
    dsimp [L, ren]
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hePH, hL₀_X (eP i) (eH j)]
    simp [eH.injective.eq_iff]
  · intro i₁ i₂ j hne g
    dsimp [L, ren]
    simp only [map_mul, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hePH]
    exact hL₀_pcoll (eP i₁) (eP i₂) (eH j) (fun h => hne (eP.injective h)) _
  · intro i j₁ j₂ hne g
    dsimp [L, ren]
    simp only [map_mul, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hePH]
    exact hL₀_hcoll (eP i) (eH j₁) (eH j₂) (fun h => hne (eH.injective h)) _
  · intro v g
    dsimp [L, ren]
    simp only [map_mul, map_sub, map_pow, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    exact hL₀_bool (ePH v) _
  · intro i g hdeg
    have hren_X : ∀ j : H, ren (MvPolynomial.X (i, j)) = MvPolynomial.X (eP i, eH j) := by
      intro j
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hePH]
    have hren_tot : ren ((1 - ∑ j : H, MvPolynomial.X (i, j)) * g) =
        (1 - ∑ j' : Fin N, MvPolynomial.X (eP i, j')) * ren g := by
      simp only [map_mul, map_sub, map_one, map_sum, hren_X]
      congr 2
      exact Fintype.sum_equiv eH (fun j => MvPolynomial.X (eP i, eH j))
        (fun j' => MvPolynomial.X (eP i, j')) (fun _ => rfl)
    have hdeg_ren : ((1 - ∑ j' : Fin N, MvPolynomial.X (eP i, j')) * ren g).totalDegree ≤ d := by
      rw [← hren_tot]
      exact (MvPolynomial.totalDegree_rename_le ePH _).trans hdeg
    dsimp [L]
    change L₀ (ren ((1 - ∑ j : H, MvPolynomial.X (i, j)) * g)) = 0
    rw [hren_tot]
    exact hL₀_tot (eP i) (ren g) hdeg_ren

/-- **Single-Matched-Pair $\neg\mathcal{PHP}$ Linear Design over Any Commutative Ring**:
When $2d \le |H|$ ($d \ge 1$), matching a chosen pigeon `i₀ : P` to a chosen hole `j₀ : H`
and running `exists_octet_linearMap` on `{i // i ≠ i₀} × {j // j ≠ j₀}` with secondary hole
`j₁ ≠ j₀` yields an `R`-linear design `L` whose column-`j₀` vector on `P` is the exact standard
basis vector $e_{i_0}$ (`L (X (i, j₀)) = δ_{i, i₀}`) and whose column sums on all holes agree
across every choice of `i₀ : P`. -/
theorem exists_basis_octet_linearMap (R : Type) [CommRing R] (P H : Type) [Fintype P] [Fintype H]
    (d : ℕ) (hd : 1 ≤ d) (hH : 2 * d ≤ Fintype.card H)
    (i₀ : P) (j₀ j₁ : H) (hj : j₀ ≠ j₁) :
    ∃ L : MvPolynomial (P × H) R →ₗ[R] R,
      L 1 = 1 ∧
      (∀ (i : P) (j : H),
        L (MvPolynomial.X (i, j)) =
          if j = j₀ then (if i = i₀ then 1 else 0)
          else if j = j₁ then (if i = i₀ then 0 else 1)
          else 0) ∧
      (∀ (i₁ i₂ : P) (j : H), i₁ ≠ i₂ → ∀ g : MvPolynomial (P × H) R,
        L ((MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j)) * g) = 0) ∧
      (∀ (i : P) (ja jb : H), ja ≠ jb → ∀ g : MvPolynomial (P × H) R,
        L ((MvPolynomial.X (i, ja) * MvPolynomial.X (i, jb)) * g) = 0) ∧
      (∀ (v : P × H) (g : MvPolynomial (P × H) R),
        L ((MvPolynomial.X v ^ 2 - MvPolynomial.X v) * g) = 0) ∧
      (∀ (i : P) (g : MvPolynomial (P × H) R),
        ((1 - ∑ j : H, MvPolynomial.X (i, j)) * g).totalDegree ≤ d →
        L ((1 - ∑ j : H, MvPolynomial.X (i, j)) * g) = 0) := by
  let P' := { i : P // i ≠ i₀ }
  let H' := { j : H // j ≠ j₀ }
  have hcardH' : Fintype.card H' + 1 = Fintype.card H := by
    have hpos : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨j₀⟩
    have hc := Fintype.card_subtype_compl (fun j : H => j = j₀)
    have h1 : Fintype.card { j : H // j = j₀ } = 1 := Fintype.card_unique
    rw [h1] at hc
    change Fintype.card H' = Fintype.card H - 1 at hc
    omega
  have hH' : 2 * d ≤ Fintype.card H' + 1 := by omega
  rcases exists_octet_linearMap R P' H' d hd hH' ⟨j₁, hj.symm⟩ with
    ⟨L', h1', hX', hpcoll', hhcoll', hbool', htot'⟩
  let σ : P × H → MvPolynomial (P' × H') R := fun v =>
    if hi : v.1 = i₀ then
      if v.2 = j₀ then 1 else 0
    else if hj' : v.2 = j₀ then
      0
    else
      MvPolynomial.X (⟨v.1, hi⟩, ⟨v.2, hj'⟩)
  have hσ_deg : ∀ v : P × H, (σ v).totalDegree ≤ 1 := by
    intro v
    dsimp [σ]
    split_ifs
    · simp
    · simp
    · simp
    · exact totalDegree_X_le_one_ring _
  let φ : MvPolynomial (P × H) R →ₐ[R] MvPolynomial (P' × H') R := MvPolynomial.aeval σ
  let L : MvPolynomial (P × H) R →ₗ[R] R := L'.comp φ.toLinearMap
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change L' (φ 1) = 1
    rw [map_one, h1']
  · intro i j
    change L' (φ (MvPolynomial.X (i, j))) = _
    rw [MvPolynomial.aeval_X]
    dsimp [σ]
    by_cases hi : i = i₀
    · subst hi
      by_cases hj' : j = j₀
      · subst hj'; simp [h1']
      · simp [hj']
    · simp only [hi, ↓reduceDIte]
      by_cases hj' : j = j₀
      · subst hj'; simp
      · simp only [hj', ↓reduceDIte, hX']
        by_cases hj1 : j = j₁
        · subst hj1; simp
        · have hne_sub : (⟨j, hj'⟩ : H') ≠ ⟨j₁, hj.symm⟩ :=
            fun h => hj1 (congrArg Subtype.val h)
          simp [hj1, hne_sub]
  · intro i₁ i₂ j hne g
    change L' (φ ((MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j)) * g)) = 0
    dsimp [φ]
    simp only [map_mul, MvPolynomial.aeval_X]
    dsimp [σ]
    by_cases hj0 : j = j₀
    · subst hj0
      by_cases hi₁ : i₁ = i₀
      · subst hi₁
        have hi₂ : i₂ ≠ i₁ := hne.symm
        simp [hi₂]
      · simp [hi₁]
    · by_cases hi₁ : i₁ = i₀
      · subst hi₁; simp [hj0]
      · by_cases hi₂ : i₂ = i₀
        · subst hi₂; simp [hj0]
        · simp only [hi₁, hi₂, hj0, ↓reduceDIte]
          exact hpcoll' ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ⟨j, hj0⟩ (fun h => hne (congrArg Subtype.val h)) (φ g)
  · intro i ja jb hne g
    change L' (φ ((MvPolynomial.X (i, ja) * MvPolynomial.X (i, jb)) * g)) = 0
    dsimp [φ]
    simp only [map_mul, MvPolynomial.aeval_X]
    dsimp [σ]
    by_cases hi : i = i₀
    · subst hi
      by_cases hja : ja = j₀
      · subst hja
        have hjb : jb ≠ ja := hne.symm
        simp [hjb]
      · simp [hja]
    · simp only [hi, ↓reduceDIte]
      by_cases hja : ja = j₀
      · subst hja; simp
      · by_cases hjb : jb = j₀
        · subst hjb; simp
        · simp only [hja, hjb, ↓reduceDIte]
          exact hhcoll' ⟨i, hi⟩ ⟨ja, hja⟩ ⟨jb, hjb⟩ (fun h => hne (congrArg Subtype.val h)) (φ g)
  · intro v g
    change L' (φ ((MvPolynomial.X v ^ 2 - MvPolynomial.X v) * g)) = 0
    dsimp [φ]
    simp only [map_mul, map_sub, map_pow, MvPolynomial.aeval_X]
    dsimp [σ]
    split_ifs
    · simp
    · simp
    · simp
    · exact hbool' _ (φ g)
  · intro i g hdeg
    change L' (φ ((1 - ∑ j : H, MvPolynomial.X (i, j)) * g)) = 0
    by_cases hi : i = i₀
    · subst hi
      have hsum1 : (∑ j : H, φ (MvPolynomial.X (i, j))) = 1 := by
        have hterm : ∀ j : H, φ (MvPolynomial.X (i, j)) = if j = j₀ then 1 else 0 := by
          intro j
          dsimp [φ]
          rw [MvPolynomial.aeval_X]
          dsimp [σ]
          simp
        simp_rw [hterm]
        simp
      have hφ0 : φ ((1 - ∑ j : H, MvPolynomial.X (i, j)) * g) = 0 := by
        simp only [φ, map_mul, map_sub, map_one, map_sum]
        change (1 - ∑ j : H, φ (MvPolynomial.X (i, j))) * φ g = 0
        rw [hsum1, sub_self, zero_mul]
      rw [hφ0, map_zero]
    · have hsum_sub : (∑ j : H, φ (MvPolynomial.X (i, j))) =
          ∑ j' : H', MvPolynomial.X (⟨i, hi⟩, j') := by
        have hterm : ∀ j : H, φ (MvPolynomial.X (i, j)) =
            if hj' : j = j₀ then 0 else MvPolynomial.X (⟨i, hi⟩, ⟨j, hj'⟩) := by
          intro j
          dsimp [φ]
          rw [MvPolynomial.aeval_X]
          dsimp [σ]
          simp [hi]
        simp_rw [hterm]
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j₀)]
        simp only [↓reduceDIte, add_zero]
        refine Finset.sum_bij (fun j hj_mem => (⟨j, (Finset.mem_erase.mp hj_mem).1⟩ : H'))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro a ha b hb hab
          exact congrArg Subtype.val hab
        · intro b _
          have hb_mem : b.1 ∈ (Finset.univ : Finset H).erase j₀ :=
            Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ b.1⟩
          exact ⟨b.1, hb_mem, Subtype.ext rfl⟩
        · intro a ha
          have hne0 : a ≠ j₀ := (Finset.mem_erase.mp ha).1
          simp [hne0]
      have hφ_eq : φ ((1 - ∑ j : H, MvPolynomial.X (i, j)) * g) =
          (1 - ∑ j' : H', MvPolynomial.X ((⟨i, hi⟩ : P'), j')) * φ g := by
        simp only [φ, map_mul, map_sub, map_one, map_sum]
        change (1 - ∑ j : H, φ (MvPolynomial.X (i, j))) * φ g = _
        rw [hsum_sub]
      have hdeg' :
          ((1 - ∑ j' : H', MvPolynomial.X ((⟨i, hi⟩ : P'), j')) * φ g).totalDegree ≤ d := by
        rw [← hφ_eq]
        exact (totalDegree_aeval_le_of_le_one σ hσ_deg _).trans hdeg
      rw [hφ_eq]
      exact htot' ⟨i, hi⟩ (φ g) hdeg'

/-- **Constructive Degree-$d$ Design on `negPHPSystemOn P H p`**:
For every `p, d : ℕ` with $d \ge 1$ and $2d \le |H| + 1$, and any `hInit : H`, there exists a
degree-$d$ design `L` for `negPHPSystemOn P H p` satisfying `L (X (i, j)) = δ_{j, hInit}`. -/
theorem exists_octet_design (P H : Type) [Fintype P] [Fintype H] (p d : ℕ)
    (hd : 1 ≤ d) (hH : 2 * d ≤ Fintype.card H + 1) (hInit : H) :
    ∃ L : LowDegPoly (P × H) p d → ZMod p,
      IsDesign (negPHPSystemOn P H p) d L ∧
      (∀ g h : LowDegPoly (P × H) p d, L (g + h) = L g + L h) ∧
      (∀ (a : ZMod p) (g : LowDegPoly (P × H) p d), L (a • g) = a * L g) ∧
      (∀ (i : P) (j : H) (hdeg : (MvPolynomial.X (R := ZMod p) (i, j)).totalDegree ≤ d),
        L ⟨MvPolynomial.X (i, j), hdeg⟩ = if j = hInit then 1 else 0) := by
  rcases exists_octet_linearMap (ZMod p) P H d hd hH hInit with
    ⟨Llin, h1, hX, hpcoll, hhcoll, hbool, htot⟩
  let L : LowDegPoly (P × H) p d → ZMod p := fun g => Llin g.1
  refine ⟨L, ?_, fun g h => Llin.map_add g.1 h.1, fun a g => Llin.map_smul a g.1, ?_⟩
  · refine ⟨?_, fun g h => Llin.map_add g.1 h.1, ?_⟩
    · intro a
      change Llin (MvPolynomial.C a) = a
      rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, Llin.map_smul, h1,
        smul_eq_mul, mul_one]
    · intro f hf g hfg
      dsimp [L]
      rcases hf with (((⟨i₁, i₂, j, hne, rfl⟩ | ⟨i, j₁, j₂, hne, rfl⟩) | ⟨i, rfl⟩) | ⟨v, rfl⟩)
      · exact hpcoll i₁ i₂ j hne g.1
      · exact hhcoll i j₁ j₂ hne g.1
      · exact htot i g.1 hfg
      · exact hbool v g.1
  · intro i j _
    exact hX i j

/-- **Constructive Single-Matched-Pair Degree-$d$ Design on `negPHPSystemOn P H p`**:
When $2d \le |H|$ ($d \ge 1$), for any `i₀ : P` and `j₀ ≠ j₁ : H`, there exists a degree-$d$
design `L` for `negPHPSystemOn P H p` whose column-`j₀` evaluations equal the standard basis
vector $e_{i_0}$. -/
theorem exists_basis_octet_design (P H : Type) [Fintype P] [Fintype H] (p d : ℕ)
    (hd : 1 ≤ d) (hH : 2 * d ≤ Fintype.card H)
    (i₀ : P) (j₀ j₁ : H) (hj : j₀ ≠ j₁) :
    ∃ L : LowDegPoly (P × H) p d → ZMod p,
      IsDesign (negPHPSystemOn P H p) d L ∧
      (∀ (i : P) (j : H) (hdeg : (MvPolynomial.X (R := ZMod p) (i, j)).totalDegree ≤ d),
        L ⟨MvPolynomial.X (i, j), hdeg⟩ =
          if j = j₀ then (if i = i₀ then 1 else 0)
          else if j = j₁ then (if i = i₀ then 0 else 1)
          else 0) := by
  rcases exists_basis_octet_linearMap (ZMod p) P H d hd hH i₀ j₀ j₁ hj with
    ⟨Llin, h1, hX, hpcoll, hhcoll, hbool, htot⟩
  let L : LowDegPoly (P × H) p d → ZMod p := fun g => Llin g.1
  refine ⟨L, ?_, fun i j _ => hX i j⟩
  refine ⟨?_, fun g h => Llin.map_add g.1 h.1, ?_⟩
  · intro a
    change Llin (MvPolynomial.C a) = a
    rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, Llin.map_smul, h1,
      smul_eq_mul, mul_one]
  · intro f hf g hfg
    dsimp [L]
    rcases hf with (((⟨i₁, i₂, j, hne, rfl⟩ | ⟨i, ja, jb, hne, rfl⟩) | ⟨i, rfl⟩) | ⟨v, rfl⟩)
    · exact hpcoll i₁ i₂ j hne g.1
    · exact hhcoll i ja jb hne g.1
    · exact htot i g.1 hfg
    · exact hbool v g.1

end TruthMines.Results.PHPPseudoSolutions

