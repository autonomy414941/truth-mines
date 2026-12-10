module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import TruthMines.MultipartiteQuadrilateralRamsey.Foundations

/-!
# Parity-Codegree and All-Part Claw Upper-Bound Engines

This module develops four pure-integer upper-bound engines for multipartite quadrilateral Ramsey
numbers `r_p(C_4, k)` and applies them to numerical bounds in Table 1 of
Dybizbański and Rowshan (*Australas. J. Combin.* 94(2), 258–266, 2026):

* **Parity-codegree inequality**: in every `C_4`-free graph `G` on `N` vertices,
  `∑ u, (d(u) * (d(u) - 1) + d(u) % 2) ≤ N * (N - 1)`.
* **Discrete Jensen / balanced-sum lower bound**: for any nondecreasing `f : ℕ → ℕ` with nondecreasing forward
  differences (`a ≤ b → f (a + 1) + f b ≤ f a + f (b + 1)`), supporting-line duality at `q = M / m`
  gives `(M % m) * f (q + 1) + (m - M % m) * f q ≤ ∑ i ∈ s, f (d i)` whenever `m = s.card > 0` and `M ≤ ∑ i ∈ s, d i`.
* **Four decidable upper-bound criteria** (single-color and all-color parity-codegree, plus
  single-color and all-color all-part claw counting).
* **Universal closed-form upper bounds**: for all `p ≥ 2` and `k ≥ 1`,
  `r_p(C_4, k) ≤ k * k / (p - 1) + k + 1`, together with Dybizbański–Rowshan Theorem 4.1
  (`r_p(C_4, k) ≤ (k + 1)^2 / 2 - 1` for `p ≥ 3, k ≥ 2`) and universal existence of `r_p(C_4, k)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.MultipartiteQuadrilateralRamsey

open scoped BigOperators

instance instDecidableAdjCompleteMultipartite (p n : ℕ) :
    DecidableRel (completeMultipartiteGraph p n).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 ≠ v.1))

instance instDecidableAdjColorGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : Sym2 V → Fin k) (i : Fin k) :
    DecidableRel (colorGraph G c i).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ c s(u, v) = i))

/-- Ordered-pair claw weight `d * (d - 1)`. -/
def sqSub (d : ℕ) : ℕ :=
  d * (d - 1)

theorem sqSub_succ (d : ℕ) : sqSub (d + 1) = sqSub d + 2 * d := by
  cases d with
  | zero => rfl
  | succ m =>
    dsimp [sqSub]
    ring

/-- Parity-sharpened codegree weight `g(d) = d * (d - 1) + (d % 2)`. -/
def parityCodegreeTerm (d : ℕ) : ℕ :=
  d * (d - 1) + d % 2

theorem parityCodegreeTerm_succ (d : ℕ) :
    parityCodegreeTerm (d + 1) = parityCodegreeTerm d + (4 * (d / 2) + 1) := by
  have hsq : (d + 1) * d = d * (d - 1) + 2 * d := sqSub_succ d
  dsimp [parityCodegreeTerm]
  omega

/-- Balanced discrete-convex minimum of `cnt` nonnegative integers summing to at least `tot`. -/
def balancedSum (f : ℕ → ℕ) (tot cnt : ℕ) : ℕ :=
  (tot % cnt) * f (tot / cnt + 1) + (cnt - tot % cnt) * f (tot / cnt)

private theorem supporting_line_le (f : ℕ → ℕ)
    (hmono : ∀ x : ℕ, f x ≤ f (x + 1))
    (hconv : ∀ a b : ℕ, a ≤ b → f (a + 1) + f b ≤ f a + f (b + 1))
    (q d : ℕ) :
    f q + d * (f (q + 1) - f q) ≤ f d + q * (f (q + 1) - f q) := by
  have hfq : f q + (f (q + 1) - f q) = f (q + 1) := Nat.add_sub_of_le (hmono q)
  refine (Nat.le_or_ge q d).elim (fun hqd => ?_) (fun hdq => ?_)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hqd
    induction t with
    | zero => simp
    | succ t ih =>
      have hc := hconv q (q + t) (Nat.le_add_right q t)
      have hstep : (f (q + 1) - f q) + f (q + t) ≤ f (q + t + 1) := by omega
      have hmul : (q + (t + 1)) * (f (q + 1) - f q) =
          (q + t) * (f (q + 1) - f q) + (f (q + 1) - f q) := by ring
      rw [hmul]
      have hassoc : q + (t + 1) = q + t + 1 := by omega
      rw [hassoc]
      omega
  · obtain ⟨t, hqt⟩ := Nat.exists_eq_add_of_le hdq
    induction t generalizing d with
    | zero =>
      have heq : d = q := by omega
      subst heq
      simp
    | succ t ih =>
      have hd1 : d + 1 ≤ q := by omega
      have hih := ih (d + 1) hd1 (by omega)
      have hc := hconv d q hdq
      have hstep : f (d + 1) ≤ f d + (f (q + 1) - f q) := by omega
      have hmul : (d + 1) * (f (q + 1) - f q) =
          d * (f (q + 1) - f q) + (f (q + 1) - f q) := by ring
      rw [hmul] at hih
      omega

/-- Discrete Jensen inequality with sum monotonicity. -/
theorem balancedSum_le_sum {ι : Type*} (f : ℕ → ℕ)
    (hmono : ∀ x : ℕ, f x ≤ f (x + 1))
    (hconv : ∀ a b : ℕ, a ≤ b → f (a + 1) + f b ≤ f a + f (b + 1))
    (s : Finset ι) (hs : 0 < s.card) (d : ι → ℕ) {tot : ℕ}
    (htot : tot ≤ ∑ i ∈ s, d i) :
    balancedSum f tot s.card ≤ ∑ i ∈ s, f (d i) := by
  let m := s.card
  let q := tot / m
  let r := tot % m
  let delta := f (q + 1) - f q
  have hr : r < m := Nat.mod_lt tot hs
  have hdiv : m * q + r = tot := Nat.div_add_mod tot m
  have hfq : f q + delta = f (q + 1) := Nat.add_sub_of_le (hmono q)
  have hsum_line : ∑ i ∈ s, (f q + d i * delta) ≤ ∑ i ∈ s, (f (d i) + q * delta) :=
    Finset.sum_le_sum (fun i _ => supporting_line_le f hmono hconv q (d i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, ← Finset.sum_mul] at hsum_line
  have htot_mul : tot * delta ≤ (∑ i ∈ s, d i) * delta := Nat.mul_le_mul_right delta htot
  have hbal : balancedSum f tot m = r * (f q + delta) + (m - r) * f q := by
    dsimp [balancedSum, m, q, r]
    rw [hfq]
  have hbal_eq : r * (f q + delta) + (m - r) * f q = m * f q + r * delta := by
    have hrm : r + (m - r) = m := Nat.add_sub_of_le (Nat.le_of_lt hr)
    calc r * (f q + delta) + (m - r) * f q
        = (r + (m - r)) * f q + r * delta := by ring
      _ = m * f q + r * delta := by rw [hrm]
  have hmq : tot * delta = s.card * (q * delta) + r * delta := by
    rw [← hdiv]
    dsimp [m]
    ring
  change balancedSum f tot m ≤ ∑ i ∈ s, f (d i)
  rw [hbal, hbal_eq]
  dsimp [m] at *
  omega

theorem sqSub_balancedSum_le_sum {ι : Type*} (s : Finset ι) (hs : 0 < s.card)
    (d : ι → ℕ) {tot : ℕ} (htot : tot ≤ ∑ i ∈ s, d i) :
    balancedSum sqSub tot s.card ≤ ∑ i ∈ s, sqSub (d i) := by
  refine balancedSum_le_sum sqSub (fun x => ?_) (fun a b hab => ?_) s hs d htot
  · rw [sqSub_succ]
    omega
  · rw [sqSub_succ, sqSub_succ]
    omega

theorem parityCodegreeTerm_balancedSum_le_sum {ι : Type*} (s : Finset ι) (hs : 0 < s.card)
    (d : ι → ℕ) {tot : ℕ} (htot : tot ≤ ∑ i ∈ s, d i) :
    balancedSum parityCodegreeTerm tot s.card ≤ ∑ i ∈ s, parityCodegreeTerm (d i) := by
  refine balancedSum_le_sum parityCodegreeTerm (fun x => ?_) (fun a b hab => ?_) s hs d htot
  · rw [parityCodegreeTerm_succ]
    omega
  · rw [parityCodegreeTerm_succ, parityCodegreeTerm_succ]
    have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
    omega

/-- Explicit quadratic lower bound `n * (n - k) ≤ k * balancedSum sqSub n k` for `k ≤ n` and `0 < k`. -/
theorem mul_sqSub_balancedSum_ge {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    n * (n - k) ≤ k * balancedSum sqSub n k := by
  have hr_lt : n % k < k := Nat.mod_lt n hk
  have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
  unfold balancedSum
  generalize n / k = q at hdiv ⊢
  generalize n % k = r at hr_lt hdiv ⊢
  cases q with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add] at hdiv
    omega
  | succ q' =>
    obtain ⟨t, rfl⟩ : ∃ t, k = r + t := ⟨k - r, by omega⟩
    have hn_eq : n = (r + t) * (q' + 1) + r := hdiv.symm
    have hsub1 : r + t - r = t := by omega
    have hsub2 : n - (r + t) = (r + t) * q' + r := by
      have : (r + t) * (q' + 1) + r = ((r + t) * q' + r) + (r + t) := by ring
      omega
    rw [hsub1, hsub2, hn_eq]
    dsimp [sqSub]
    have hident :
        ((r + t) * (q' + 1) + r) * ((r + t) * q' + r) + r * t =
        (r + t) * (r * ((q' + 1 + 1) * (q' + 1)) + t * ((q' + 1) * q')) := by ring
    omega

private theorem card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      by_cases hP : P x
      · exact Or.inl ⟨hx, hP⟩
      · exact Or.inr ⟨hx, hP⟩
  · rw [Finset.disjoint_left]
    intro x h₁ h₂
    exact (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2

/-- Every finite set admitting a fixed-point-free involution has even cardinality. -/
theorem even_card_of_fixedPointFreeInvolution {α : Type*} [DecidableEq α] :
    ∀ (S : Finset α) (σ : α → α),
      (∀ x ∈ S, σ x ∈ S) →
      (∀ x ∈ S, σ (σ x) = x) →
      (∀ x ∈ S, σ x ≠ x) →
      2 ∣ S.card := by
  intro S
  refine Nat.strongRecOn (motive := fun m => ∀ T : Finset α, T.card = m →
    ∀ σ : α → α, (∀ x ∈ T, σ x ∈ T) → (∀ x ∈ T, σ (σ x) = x) → (∀ x ∈ T, σ x ≠ x) →
      2 ∣ T.card) S.card ?_ S rfl
  intro m ih T hcard σ hmem hinv hne
  by_cases hemp : T = ∅
  · subst hemp
    exact ⟨0, rfl⟩
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨x, hx⟩
    let y := σ x
    have hy : y ∈ T := hmem x hx
    have hxy : x ≠ y := (hne x hx).symm
    let T' := (T.erase y).erase x
    have hx_er : x ∈ T.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
    have hc1 : T'.card + 1 = (T.erase y).card := Finset.card_erase_add_one hx_er
    have hc2 : (T.erase y).card + 1 = T.card := Finset.card_erase_add_one hy
    have hlt : T'.card < m := by omega
    have hmem' : ∀ z ∈ T', σ z ∈ T' := by
      intro z hz
      have hz1 := Finset.mem_erase.mp hz
      have hz2 := Finset.mem_erase.mp hz1.2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem z hz2.2⟩⟩
      · intro hszx
        have hzy : z = y := by
          rw [← hinv z hz2.2, hszx]
        exact hz2.1 hzy
      · intro hszy
        have hzx : z = x := by
          have := congrArg σ hszy
          rw [hinv z hz2.2, hinv x hx] at this
          exact this
        exact hz1.1 hzx
    have hdvd : 2 ∣ T'.card :=
      ih T'.card hlt T' rfl σ hmem'
        (fun z hz => hinv z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
        (fun z hz => hne z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
    rcases hdvd with ⟨c, hc⟩
    exact ⟨c + 1, by omega⟩

theorem card_offDiag_eq_sqSub {α : Type*} [DecidableEq α] (s : Finset α) :
    s.offDiag.card = sqSub s.card := by
  have hunion : s.offDiag ∪ s.image (fun x => (x, x)) = s ×ˢ s := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_offDiag, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro (⟨hx, hy, _⟩ | ⟨z, hz, heq⟩)
      · exact ⟨hx, hy⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hz, hz⟩
    · rintro ⟨hx, hy⟩
      by_cases hxy : x = y
      · subst hxy
        exact Or.inr ⟨x, hx, rfl⟩
      · exact Or.inl ⟨hx, hy, hxy⟩
  have hdisj : Disjoint s.offDiag (s.image (fun x => (x, x))) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h₁ h₂
    rcases Finset.mem_image.mp h₂ with ⟨z, _, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact (Finset.mem_offDiag.mp h₁).2.2 rfl
  have hcard : s.offDiag.card + s.card = s.card * s.card := by
    have himg : (s.image (fun x => (x, x))).card = s.card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    calc s.offDiag.card + s.card
        = s.offDiag.card + (s.image (fun x => (x, x))).card := by rw [himg]
      _ = (s ×ˢ s).card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
      _ = s.card * s.card := Finset.card_product s s
  cases hc : s.card with
  | zero =>
    rw [hc] at hcard
    dsimp [sqSub]
    omega
  | succ m =>
    rw [hc] at hcard
    dsimp [sqSub]
    have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

/-! ## Graph-Theoretic Parity-Codegree and Part-Claw Inequalities -/

/-- Explicit Finset of neighbors of `u` in `G`. -/
def neighborFinsetOf {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter (G.Adj u)

/-- Degree of `u` in `G`. -/
def degreeOf {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : ℕ :=
  (neighborFinsetOf G u).card

/-- Handshaking parity: the sum of all vertex degrees in any finite simple graph is even. -/
theorem even_sum_degreeOf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 ∣ ∑ u : V, degreeOf G u := by
  let D : Finset (V × V) := Finset.univ.filter (fun e => G.Adj e.1 e.2)
  have hD_eq : D = Finset.univ.biUnion
      (fun u : V => (neighborFinsetOf G u).image (fun v => (u, v))) := by
    ext ⟨x, y⟩
    simp [D, neighborFinsetOf]
  have hD_card : D.card = ∑ u : V, degreeOf G u := by
    rw [hD_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro u₁ _ u₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [← hD_card]
  refine even_card_of_fixedPointFreeInvolution D Prod.swap ?_ (fun e _ => Prod.swap_swap e) ?_
  · intro ⟨x, y⟩ he
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.symm
  · intro ⟨x, y⟩ he hswap
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact G.ne_of_adj he (Prod.mk.inj hswap).2

/-- **Parity-codegree inequality**: in every `C_4`-free graph `G` on `V`,
`∑ u : V, (d(u) * (d(u) - 1) + d(u) % 2) ≤ |V| * (|V| - 1)`. -/
theorem sum_parityCodegreeTerm_le_of_noQuadrilateral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hq : ¬ HasQuadrilateral G) :
    ∑ u : V, parityCodegreeTerm (degreeOf G u) ≤ sqSub (Fintype.card V) := by
  classical
  let matched (u : V) : Finset V :=
    (neighborFinsetOf G u).filter (fun v => ∃ z ∈ neighborFinsetOf G u, G.Adj v z)
  let isolated (u : V) : Finset V :=
    (neighborFinsetOf G u).filter (fun v => ¬ ∃ z ∈ neighborFinsetOf G u, G.Adj v z)
  let unmatchedFrom (u : V) : Finset (V × V) :=
    (isolated u).image (fun v => (u, v))
  have hiso_mod : ∀ u : V, (degreeOf G u) % 2 ≤ (unmatchedFrom u).card := by
    intro u
    have hcard_img : (unmatchedFrom u).card = (isolated u).card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    have hpart : (matched u).card + (isolated u).card = degreeOf G u :=
      card_filter_add_card_filter_not (neighborFinsetOf G u)
        (fun v => ∃ z ∈ neighborFinsetOf G u, G.Adj v z)
    let partner (v : V) : V :=
      if h : ∃ z ∈ neighborFinsetOf G u, G.Adj v z then Classical.choose h else v
    have heven : 2 ∣ (matched u).card := by
      refine even_card_of_fixedPointFreeInvolution (matched u) partner ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvN, hex⟩
        have hw := Classical.choose_spec hex
        have hdef : partner v = Classical.choose hex := by simp [partner, hex]
        rw [hdef]
        exact Finset.mem_filter.mpr ⟨hw.1, ⟨v, hvN, hw.2.symm⟩⟩
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvN, hex⟩
        have hw := Classical.choose_spec hex
        let w := Classical.choose hex
        have hdef₁ : partner v = w := by simp [partner, hex, w]
        have hexw : ∃ z ∈ neighborFinsetOf G u, G.Adj w z := ⟨v, hvN, hw.2.symm⟩
        have hw' := Classical.choose_spec hexw
        let w' := Classical.choose hexw
        have hdef₂ : partner w = w' := by simp [partner, hexw, w']
        rw [hdef₁, hdef₂]
        by_contra hne
        have huN : G.Adj u v := (Finset.mem_filter.mp hvN).2
        have huw : G.Adj u w := (Finset.mem_filter.mp hw.1).2
        have huw' : G.Adj u w' := (Finset.mem_filter.mp hw'.1).2
        refine hq ((hasQuadrilateral_iff G).mpr ?_)
        exact ⟨u, v, w, w', G.ne_of_adj huw, Ne.symm hne, huN, hw.2, hw'.2, huw'.symm⟩
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨_, hex⟩
        have hw := Classical.choose_spec hex
        have hdef : partner v = Classical.choose hex := by simp [partner, hex]
        rw [hdef]
        exact (G.ne_of_adj hw.2).symm
    rcases heven with ⟨c, hc⟩
    omega
  let A : Finset (V × V) := Finset.univ.biUnion (fun w : V => (neighborFinsetOf G w).offDiag)
  let B : Finset (V × V) := Finset.univ.biUnion unmatchedFrom
  have hA_card : A.card = ∑ w : V, sqSub (degreeOf G w) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun w _ => ?_)
      exact card_offDiag_eq_sqSub (neighborFinsetOf G w)
    · intro w₁ _ w₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro ⟨x, y⟩ h₁ h₂
      rcases Finset.mem_offDiag.mp h₁ with ⟨hx₁, hy₁, hxy⟩
      rcases Finset.mem_offDiag.mp h₂ with ⟨hx₂, hy₂, _⟩
      have hwx₁ : G.Adj w₁ x := (Finset.mem_filter.mp hx₁).2
      have hwy₁ : G.Adj w₁ y := (Finset.mem_filter.mp hy₁).2
      have hwx₂ : G.Adj w₂ x := (Finset.mem_filter.mp hx₂).2
      have hwy₂ : G.Adj w₂ y := (Finset.mem_filter.mp hy₂).2
      exact hq ((hasQuadrilateral_iff G).mpr ⟨w₁, x, w₂, y, hne, hxy, hwx₁, hwx₂.symm, hwy₂, hwy₁.symm⟩)
  have hB_card : B.card = ∑ u : V, (unmatchedFrom u).card := by
    rw [Finset.card_biUnion]
    intro u₁ _ u₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ hA hB
    rcases Finset.mem_biUnion.mp hA with ⟨w, _, hw⟩
    rcases Finset.mem_offDiag.mp hw with ⟨hwx, hwy, _⟩
    rcases Finset.mem_biUnion.mp hB with ⟨u, _, hu⟩
    rcases Finset.mem_image.mp hu with ⟨v, hv, huv⟩
    have hux : u = x := (Prod.mk.inj huv).1
    have hvy : v = y := (Prod.mk.inj huv).2
    subst hux; subst hvy
    rcases Finset.mem_filter.mp hv with ⟨_, hno⟩
    have hwx_adj : G.Adj u w := (Finset.mem_filter.mp hwx).2.symm
    have hwy_adj : G.Adj v w := (Finset.mem_filter.mp hwy).2.symm
    exact hno ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx_adj⟩, hwy_adj⟩
  have hAB_sub : A ∪ B ⊆ (Finset.univ : Finset V).offDiag := by
    intro ⟨x, y⟩ hmem
    rcases Finset.mem_union.mp hmem with hA | hB
    · rcases Finset.mem_biUnion.mp hA with ⟨w, _, hw⟩
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, (Finset.mem_offDiag.mp hw).2.2⟩
    · rcases Finset.mem_biUnion.mp hB with ⟨u, _, hu⟩
      rcases Finset.mem_image.mp hu with ⟨v, hv, huv⟩
      have hux : u = x := (Prod.mk.inj huv).1
      have hvy : v = y := (Prod.mk.inj huv).2
      subst hux; subst hvy
      have huv_adj : G.Adj u v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, G.ne_of_adj huv_adj⟩
  have hunion : A.card + B.card ≤ sqSub (Fintype.card V) := by
    rw [← Finset.card_union_of_disjoint hAB_disj]
    calc (A ∪ B).card ≤ (Finset.univ : Finset V).offDiag.card := Finset.card_le_card hAB_sub
      _ = sqSub (Finset.univ : Finset V).card := card_offDiag_eq_sqSub _
      _ = sqSub (Fintype.card V) := by rw [Finset.card_univ]
  have hsum_split : ∑ u : V, parityCodegreeTerm (degreeOf G u) =
      (∑ u : V, sqSub (degreeOf G u)) + ∑ u : V, (degreeOf G u) % 2 := by
    rw [← Finset.sum_add_distrib]
    rfl
  have hmod_le : ∑ u : V, (degreeOf G u) % 2 ≤ B.card := by
    rw [hB_card]
    exact Finset.sum_le_sum (fun u _ => hiso_mod u)
  omega

/-- Neighbors of `u` inside part `q : Fin p` in a subgraph `H` on `Fin p × Fin n`. -/
def partNeighborFinset {p n : ℕ} (H : SimpleGraph (Fin p × Fin n))
    [DecidableRel H.Adj] (u : Fin p × Fin n) (q : Fin p) : Finset (Fin n) :=
  Finset.univ.filter (fun j => H.Adj u (q, j))

/-- Number of neighbors of `u` inside part `q : Fin p`. -/
def partDegreeOf {p n : ℕ} (H : SimpleGraph (Fin p × Fin n))
    [DecidableRel H.Adj] (u : Fin p × Fin n) (q : Fin p) : ℕ :=
  (partNeighborFinset H u q).card

/-- Per-part claw inequality: in any `C_4`-free graph `H` on `Fin p × Fin n`, summing
`d_q(u) * (d_q(u) - 1)` over all vertices `u` outside part `q` never exceeds `n * (n - 1)`. -/
theorem sum_partSqSub_le_of_noQuadrilateral {p n : ℕ}
    (H : SimpleGraph (Fin p × Fin n)) [DecidableRel H.Adj]
    (hq : ¬ HasQuadrilateral H) (q : Fin p) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q),
      sqSub (partDegreeOf H u q) ≤ sqSub n := by
  let U : Finset (Fin p × Fin n) := Finset.univ.filter (fun u => u.1 ≠ q)
  let C : Finset (Fin n × Fin n) := U.biUnion (fun u => (partNeighborFinset H u q).offDiag)
  have hC_card : C.card = ∑ u ∈ U, sqSub (partDegreeOf H u q) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun u _ => card_offDiag_eq_sqSub _)
    · intro u₁ _ u₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro ⟨j₁, j₂⟩ h₁ h₂
      rcases Finset.mem_offDiag.mp h₁ with ⟨hj₁, hj₂, hne_j⟩
      rcases Finset.mem_offDiag.mp h₂ with ⟨hk₁, hk₂, _⟩
      have ha₁ : H.Adj u₁ (q, j₁) := (Finset.mem_filter.mp hj₁).2
      have ha₂ : H.Adj u₁ (q, j₂) := (Finset.mem_filter.mp hj₂).2
      have hb₁ : H.Adj u₂ (q, j₁) := (Finset.mem_filter.mp hk₁).2
      have hb₂ : H.Adj u₂ (q, j₂) := (Finset.mem_filter.mp hk₂).2
      have hqj_ne : (q, j₁) ≠ (q, j₂) := fun h => hne_j (Prod.mk.inj h).2
      exact hq ((hasQuadrilateral_iff H).mpr
        ⟨u₁, (q, j₁), u₂, (q, j₂), hne, hqj_ne, ha₁, hb₁.symm, hb₂, ha₂.symm⟩)
  have hC_sub : C ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro ⟨j₁, j₂⟩ hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨u, _, hu⟩
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ j₁, Finset.mem_univ j₂,
      (Finset.mem_offDiag.mp hu).2.2⟩
  rw [← hC_card]
  calc C.card ≤ (Finset.univ : Finset (Fin n)).offDiag.card := Finset.card_le_card hC_sub
    _ = sqSub (Finset.univ : Finset (Fin n)).card := card_offDiag_eq_sqSub _
    _ = sqSub n := by simp

private theorem card_other_parts (p n : ℕ) (q : Fin p) :
    (Finset.univ.filter (fun v : Fin p × Fin n => v.1 ≠ q)).card = (p - 1) * n := by
  have hp : 1 ≤ p := Nat.succ_le_of_lt (Nat.zero_lt_of_lt q.2)
  have hsame : (Finset.univ.filter (fun v : Fin p × Fin n => ¬ v.1 ≠ q)).card = n := by
    have heq : Finset.univ.filter (fun v : Fin p × Fin n => ¬ v.1 ≠ q) =
        (Finset.univ : Finset (Fin n)).image (fun j => (q, j)) := by
      ext ⟨q', j⟩
      simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  have htot := card_filter_add_card_filter_not
    (Finset.univ : Finset (Fin p × Fin n)) (fun v => v.1 ≠ q)
  rw [hsame, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at htot
  have hsub : (p - 1) * n + n = p * n := by
    cases p with
    | zero => exact absurd hp (by decide)
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

private theorem sum_colors_partDegreeOf {p n k : ℕ}
    (c : Sym2 (Fin p × Fin n) → Fin k) (u : Fin p × Fin n) (q : Fin p) (huq : u.1 ≠ q) :
    ∑ i : Fin k, partDegreeOf (colorGraph (completeMultipartiteGraph p n) c i) u q = n := by
  have hunion : (Finset.univ : Finset (Fin n)) =
      Finset.univ.biUnion (fun i : Fin k =>
        partNeighborFinset (colorGraph (completeMultipartiteGraph p n) c i) u q) := by
    ext j
    simp only [partNeighborFinset, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter,
      true_and, true_iff]
    exact ⟨c s(u, (q, j)), huq, rfl⟩
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hunion, Finset.card_biUnion] at hcard
  · exact hcard
  · intro i₁ _ i₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    have hc₁ := (Finset.mem_filter.mp hj₁).2.2
    have hc₂ := (Finset.mem_filter.mp hj₂).2.2
    exact hne (hc₁.symm.trans hc₂)

private theorem partDegreeOf_sum_parts {p n : ℕ}
    (H : SimpleGraph (Fin p × Fin n)) [DecidableRel H.Adj]
    (hmp : ∀ u v, H.Adj u v → u.1 ≠ v.1) (u : Fin p × Fin n) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin p => u.1 ≠ q), partDegreeOf H u q =
      degreeOf H u := by
  have hunion : neighborFinsetOf H u =
      (Finset.univ.filter (fun q : Fin p => u.1 ≠ q)).biUnion
        (fun q => (partNeighborFinset H u q).image (fun j => (q, j))) := by
    ext ⟨q, j⟩
    simp only [neighborFinsetOf, partNeighborFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hadj
      exact ⟨q, hmp u (q, j) hadj, j, hadj, rfl⟩
    · rintro ⟨q', _, j', hadj, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hadj
  symm
  unfold degreeOf
  rw [hunion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun q _ => ?_)
    exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro q₁ _ q₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private theorem sum_colors_degreeOf {p n k : ℕ}
    (c : Sym2 (Fin p × Fin n) → Fin k) (u : Fin p × Fin n) :
    ∑ i : Fin k, degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u = (p - 1) * n := by
  have hunion : Finset.univ.filter (fun v : Fin p × Fin n => v.1 ≠ u.1) =
      Finset.univ.biUnion (fun i : Fin k =>
        neighborFinsetOf (colorGraph (completeMultipartiteGraph p n) c i) u) := by
    ext v
    simp only [neighborFinsetOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨c s(u, v), h.symm, rfl⟩, fun ⟨_, h⟩ => h.1.symm⟩
  rw [← card_other_parts p n u.1, hunion, Finset.card_biUnion]
  · rfl
  · intro i₁ _ i₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    have hc₁ := (Finset.mem_filter.mp hv₁).2.2
    have hc₂ := (Finset.mem_filter.mp hv₂).2.2
    exact hne (hc₁.symm.trans hc₂)

private theorem two_mul_half_multipartite_edges (p n : ℕ) :
    2 * (p * (p - 1) * n * n / 2) = p * (p - 1) * n * n := by
  have hdvd : 2 ∣ p * (p - 1) := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · obtain ⟨t, ht⟩ : ∃ t, p = 2 * t := ⟨p / 2, by omega⟩
      exact ⟨t * (p - 1), by rw [ht]; ring⟩
    · obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
      have hp1 : p - 1 = 2 * t := by omega
      exact ⟨(2 * t + 1) * t, by rw [hp1, ht]; ring⟩
  rcases hdvd with ⟨c, hc⟩
  have hmul : p * (p - 1) * n * n = 2 * (c * n * n) := by rw [hc]; ring
  rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Even-degree pigeonhole principle on `K_n^p`: every `k`-coloring (`k ≥ 1`) admits a color class
whose degree sum is at least `2 * ⌈(|E(K_n^p)|) / k⌉`. -/
theorem exists_color_sum_degreeOf_ge {p n k : ℕ} (hk : 0 < k)
    (c : Sym2 (Fin p × Fin n) → Fin k) :
    ∃ i : Fin k,
      2 * ((p * (p - 1) * n * n / 2 + k - 1) / k) ≤
        ∑ u : Fin p × Fin n,
          degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u := by
  let halfTotal := p * (p - 1) * n * n / 2
  let minEdges := (halfTotal + k - 1) / k
  by_contra hnone
  simp only [not_exists, not_le] at hnone
  change ∀ i : Fin k,
    ∑ u : Fin p × Fin n,
      degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u < 2 * minEdges at hnone
  have hmin_pos : 1 ≤ minEdges := by
    have h0 := hnone ⟨0, hk⟩
    omega
  have hhalf_pos : 1 ≤ halfTotal := by
    by_contra hh0
    have hhz : halfTotal = 0 := by omega
    have hmz : minEdges = 0 := by
      dsimp [minEdges]
      rw [hhz, Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)
    omega
  have hle_each : ∀ i : Fin k,
      ∑ u : Fin p × Fin n,
        degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u ≤ 2 * (minEdges - 1) := by
    intro i
    rcases even_sum_degreeOf (colorGraph (completeMultipartiteGraph p n) c i) with ⟨e, he⟩
    have hlt := hnone i
    omega
  have hsum_all : ∑ i : Fin k, ∑ u : Fin p × Fin n,
      degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u = 2 * halfTotal := by
    rw [Finset.sum_comm]
    calc ∑ u : Fin p × Fin n, ∑ i : Fin k,
          degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u
        = ∑ _u : Fin p × Fin n, (p - 1) * n :=
            Finset.sum_congr rfl (fun u _ => sum_colors_degreeOf c u)
      _ = (p * n) * ((p - 1) * n) := by simp [Finset.sum_const, smul_eq_mul]
      _ = p * (p - 1) * n * n := by ring
      _ = 2 * halfTotal := (two_mul_half_multipartite_edges p n).symm
  have hsum_le : 2 * halfTotal ≤ k * (2 * (minEdges - 1)) := by
    rw [← hsum_all]
    calc ∑ i : Fin k, ∑ u : Fin p × Fin n,
          degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u
        ≤ ∑ _i : Fin k, 2 * (minEdges - 1) := Finset.sum_le_sum (fun i _ => hle_each i)
      _ = k * (2 * (minEdges - 1)) := by simp [Finset.sum_const, smul_eq_mul]
  have hhalf_le : halfTotal ≤ k * (minEdges - 1) := by
    have : k * (2 * (minEdges - 1)) = 2 * (k * (minEdges - 1)) := by ring
    omega
  have hdiv := Nat.div_add_mod (halfTotal + k - 1) k
  have hkm : k * (minEdges - 1) + k = k * minEdges := by
    cases hm : minEdges with
    | zero => omega
    | succ q =>
      simp only [Nat.add_sub_cancel]
      ring
  change k * minEdges + (halfTotal + k - 1) % k = halfTotal + k - 1 at hdiv
  omega

/-- **Engine I (Single-Color Parity-Codegree Upper Bound)**. -/
theorem upper_of_singleColorParityCodegree {p k n : ℕ}
    (hp : 0 < p) (hk : 0 < k) (hn : 0 < n)
    (hstrict : sqSub (p * n) <
      balancedSum parityCodegreeTerm
        (2 * ((p * (p - 1) * n * n / 2 + k - 1) / k)) (p * n)) :
    MultipartiteQuadrilateralRamseyUpper p k n := by
  refine ⟨hn, fun c => ?_⟩
  rcases exists_color_sum_degreeOf_ge hk c with ⟨i, hdeg⟩
  refine ⟨i, ?_⟩
  by_contra hno
  have hup := sum_parityCodegreeTerm_le_of_noQuadrilateral
    (colorGraph (completeMultipartiteGraph p n) c i) hno
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hup
  have hcard_univ : (Finset.univ : Finset (Fin p × Fin n)).card = p * n := by simp
  have hpn : 0 < (Finset.univ : Finset (Fin p × Fin n)).card := by
    rw [hcard_univ]
    exact Nat.mul_pos hp hn
  have hlow := parityCodegreeTerm_balancedSum_le_sum Finset.univ hpn
    (degreeOf (colorGraph (completeMultipartiteGraph p n) c i)) hdeg
  rw [hcard_univ] at hlow
  omega

/-- **Engine II (All-Color Regularity Parity-Codegree Upper Bound)**. -/
theorem upper_of_allColorParityCodegree {p k n : ℕ}
    (hp : 0 < p) (hk : 0 < k) (hn : 0 < n)
    (hstrict : k * (p * n - 1) < balancedSum parityCodegreeTerm ((p - 1) * n) k) :
    MultipartiteQuadrilateralRamseyUpper p k n := by
  refine ⟨hn, fun c => ?_⟩
  by_contra hnone
  simp only [not_exists] at hnone
  have hup_each : ∀ i : Fin k,
      ∑ u : Fin p × Fin n,
        parityCodegreeTerm (degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u) ≤
      sqSub (p * n) := by
    intro i
    have h := sum_parityCodegreeTerm_le_of_noQuadrilateral
      (colorGraph (completeMultipartiteGraph p n) c i) (hnone i)
    simpa [Fintype.card_prod, Fintype.card_fin] using h
  have hlow_each : ∀ u : Fin p × Fin n,
      balancedSum parityCodegreeTerm ((p - 1) * n) k ≤
        ∑ i : Fin k,
          parityCodegreeTerm (degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u) := by
    intro u
    have hcard_k : (Finset.univ : Finset (Fin k)).card = k := by simp
    have hk_pos : 0 < (Finset.univ : Finset (Fin k)).card := by rw [hcard_k]; exact hk
    have h := parityCodegreeTerm_balancedSum_le_sum Finset.univ hk_pos
      (fun i => degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u)
      (le_of_eq (sum_colors_degreeOf c u).symm)
    simpa [hcard_k] using h
  have htot_low : (p * n) * balancedSum parityCodegreeTerm ((p - 1) * n) k ≤
      ∑ u : Fin p × Fin n, ∑ i : Fin k,
        parityCodegreeTerm (degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u) := by
    calc (p * n) * balancedSum parityCodegreeTerm ((p - 1) * n) k
        = ∑ _u : Fin p × Fin n, balancedSum parityCodegreeTerm ((p - 1) * n) k := by
            simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u : Fin p × Fin n, ∑ i : Fin k,
            parityCodegreeTerm (degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u) :=
          Finset.sum_le_sum (fun u _ => hlow_each u)
  have htot_up : ∑ u : Fin p × Fin n, ∑ i : Fin k,
        parityCodegreeTerm (degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u) ≤
      k * sqSub (p * n) := by
    rw [Finset.sum_comm]
    calc ∑ i : Fin k, ∑ u : Fin p × Fin n,
          parityCodegreeTerm (degreeOf (colorGraph (completeMultipartiteGraph p n) c i) u)
        ≤ ∑ _i : Fin k, sqSub (p * n) := Finset.sum_le_sum (fun i _ => hup_each i)
      _ = k * sqSub (p * n) := by simp [Finset.sum_const, smul_eq_mul]
  have hpn_pos : 0 < p * n := Nat.mul_pos hp hn
  have hcomb : (p * n) * balancedSum parityCodegreeTerm ((p - 1) * n) k ≤
      (p * n) * (k * (p * n - 1)) := by
    have hrw : k * sqSub (p * n) = (p * n) * (k * (p * n - 1)) := by
      dsimp [sqSub]
      ring
    omega
  have hle : balancedSum parityCodegreeTerm ((p - 1) * n) k ≤ k * (p * n - 1) :=
    Nat.le_of_mul_le_mul_left hcomb hpn_pos
  omega

/-- **Engine III (Single-Color All-Part Claw Upper Bound)**. -/
theorem upper_of_singleColorAllPartClaw {p k n : ℕ}
    (hp : 2 ≤ p) (hk : 0 < k) (hn : 0 < n)
    (hstrict : p * sqSub n <
      balancedSum sqSub
        (2 * ((p * (p - 1) * n * n / 2 + k - 1) / k)) (p * (p - 1) * n)) :
    MultipartiteQuadrilateralRamseyUpper p k n := by
  refine ⟨hn, fun c => ?_⟩
  rcases exists_color_sum_degreeOf_ge hk c with ⟨i, hdeg⟩
  refine ⟨i, ?_⟩
  by_contra hno
  let H := colorGraph (completeMultipartiteGraph p n) c i
  let W : Finset (Fin p × (Fin p × Fin n)) :=
    Finset.univ.filter (fun qu => qu.2.1 ≠ qu.1)
  have hW_by_q : W = Finset.univ.biUnion
      (fun q : Fin p =>
        (Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q)).image (fun u => (q, u))) := by
    ext ⟨q, u⟩
    simp [W]
  have hW_by_u : W = Finset.univ.biUnion
      (fun u : Fin p × Fin n =>
        (Finset.univ.filter (fun q : Fin p => u.1 ≠ q)).image (fun q => (q, u))) := by
    ext ⟨q, u⟩
    simp [W]
  have hdisj_q : ∀ q₁ ∈ (Finset.univ : Finset (Fin p)), ∀ q₂ ∈ (Finset.univ : Finset (Fin p)),
      q₁ ≠ q₂ →
      Disjoint
        ((Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q₁)).image (fun u => (q₁, u)))
        ((Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q₂)).image (fun u => (q₂, u))) := by
    intro q₁ _ q₂ _ hne
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hdisj_u : ∀ u₁ ∈ (Finset.univ : Finset (Fin p × Fin n)),
      ∀ u₂ ∈ (Finset.univ : Finset (Fin p × Fin n)), u₁ ≠ u₂ →
      Disjoint
        ((Finset.univ.filter (fun q : Fin p => u₁.1 ≠ q)).image (fun q => (q, u₁)))
        ((Finset.univ.filter (fun q : Fin p => u₂.1 ≠ q)).image (fun q => (q, u₂))) := by
    intro u₁ _ u₂ _ hne
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).2.symm
  have hW_card : W.card = p * (p - 1) * n := by
    rw [hW_by_q, Finset.card_biUnion hdisj_q]
    calc ∑ q : Fin p,
          ((Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q)).image (fun u => (q, u))).card
        = ∑ q : Fin p, (p - 1) * n := by
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
              card_other_parts p n q]
      _ = p * ((p - 1) * n) := by simp [Finset.sum_const, smul_eq_mul]
      _ = p * (p - 1) * n := by ring
  have hW_sum_deg : ∑ qu ∈ W, partDegreeOf H qu.2 qu.1 = ∑ u : Fin p × Fin n, degreeOf H u := by
    rw [hW_by_u, Finset.sum_biUnion hdisj_u]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    exact partDegreeOf_sum_parts H (fun _ _ h => h.1) u
  have hW_sum_sq : ∑ qu ∈ W, sqSub (partDegreeOf H qu.2 qu.1) ≤ p * sqSub n := by
    rw [hW_by_q, Finset.sum_biUnion hdisj_q]
    calc ∑ q : Fin p,
          ∑ qu ∈ (Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q)).image (fun u => (q, u)),
            sqSub (partDegreeOf H qu.2 qu.1)
        = ∑ q : Fin p,
            ∑ u ∈ Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q),
              sqSub (partDegreeOf H u q) := by
          refine Finset.sum_congr rfl (fun q _ => ?_)
          exact Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)
      _ ≤ ∑ _q : Fin p, sqSub n :=
          Finset.sum_le_sum (fun q _ => sum_partSqSub_le_of_noQuadrilateral H hno q)
      _ = p * sqSub n := by simp [Finset.sum_const, smul_eq_mul]
  have hW_pos : 0 < W.card := by
    rw [hW_card]
    have hp1 : 0 < p * (p - 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos hp1 hn
  have htot_w : 2 * ((p * (p - 1) * n * n / 2 + k - 1) / k) ≤
      ∑ qu ∈ W, partDegreeOf H qu.2 qu.1 := by
    rw [hW_sum_deg]
    exact hdeg
  have hlow := sqSub_balancedSum_le_sum W hW_pos
    (fun qu => partDegreeOf H qu.2 qu.1) htot_w
  rw [hW_card] at hlow
  omega

/-- **Engine IV (All-Color Per-Part Claw Upper Bound)**. -/
theorem upper_of_allColorClaw {p k n : ℕ}
    (hp : 2 ≤ p) (hk : 0 < k) (hn : 0 < n)
    (hstrict : k * (n - 1) < (p - 1) * balancedSum sqSub n k) :
    MultipartiteQuadrilateralRamseyUpper p k n := by
  refine ⟨hn, fun c => ?_⟩
  by_contra hnone
  simp only [not_exists] at hnone
  let q0 : Fin p := ⟨0, by omega⟩
  let U : Finset (Fin p × Fin n) := Finset.univ.filter (fun u => u.1 ≠ q0)
  have hU_card : U.card = (p - 1) * n := card_other_parts p n q0
  have hlow_each : ∀ u ∈ U,
      balancedSum sqSub n k ≤
        ∑ i : Fin k,
          sqSub (partDegreeOf (colorGraph (completeMultipartiteGraph p n) c i) u q0) := by
    intro u hu
    have huq : u.1 ≠ q0 := (Finset.mem_filter.mp hu).2
    have hcard_k : (Finset.univ : Finset (Fin k)).card = k := by simp
    have hk_pos : 0 < (Finset.univ : Finset (Fin k)).card := by rw [hcard_k]; exact hk
    have h := sqSub_balancedSum_le_sum Finset.univ hk_pos
      (fun i => partDegreeOf (colorGraph (completeMultipartiteGraph p n) c i) u q0)
      (le_of_eq (sum_colors_partDegreeOf c u q0 huq).symm)
    simpa [hcard_k] using h
  have htot_low : ((p - 1) * n) * balancedSum sqSub n k ≤
      ∑ u ∈ U, ∑ i : Fin k,
        sqSub (partDegreeOf (colorGraph (completeMultipartiteGraph p n) c i) u q0) := by
    rw [← hU_card]
    calc U.card * balancedSum sqSub n k
        = ∑ _u ∈ U, balancedSum sqSub n k := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ U, ∑ i : Fin k,
            sqSub (partDegreeOf (colorGraph (completeMultipartiteGraph p n) c i) u q0) :=
          Finset.sum_le_sum hlow_each
  have htot_up : ∑ u ∈ U, ∑ i : Fin k,
        sqSub (partDegreeOf (colorGraph (completeMultipartiteGraph p n) c i) u q0) ≤
      k * sqSub n := by
    rw [Finset.sum_comm]
    calc ∑ i : Fin k, ∑ u ∈ U,
          sqSub (partDegreeOf (colorGraph (completeMultipartiteGraph p n) c i) u q0)
        ≤ ∑ _i : Fin k, sqSub n := Finset.sum_le_sum (fun i _ =>
            sum_partSqSub_le_of_noQuadrilateral
              (colorGraph (completeMultipartiteGraph p n) c i) (hnone i) q0)
      _ = k * sqSub n := by simp [Finset.sum_const, smul_eq_mul]
  have hcomb : n * ((p - 1) * balancedSum sqSub n k) ≤ n * (k * (n - 1)) := by
    have h1 : ((p - 1) * n) * balancedSum sqSub n k =
        n * ((p - 1) * balancedSum sqSub n k) := by ring
    have h2 : k * sqSub n = n * (k * (n - 1)) := by
      dsimp [sqSub]
      ring
    omega
  have hle : (p - 1) * balancedSum sqSub n k ≤ k * (n - 1) :=
    Nat.le_of_mul_le_mul_left hcomb hn
  omega

/-! ## Universal Closed-Form Upper Bounds and Existence -/

private theorem div_eq_of_eq_mul_add {a b q r : ℕ} (hb : 0 < b) (hr : r < b)
    (h : a = b * q + r) : a / b = q := by
  rw [h, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem mod_eq_of_eq_mul_add {a b q r : ℕ} (hr : r < b)
    (h : a = b * q + r) : a % b = r := by
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- **Universal closed-form multipartite quadrilateral Ramsey upper bound**:
for every `p ≥ 2` and `k ≥ 1`, `r_p(C_4, k) ≤ ⌊k^2 / (p - 1)⌋ + k + 1`. -/
theorem upper_closedForm_allParts {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    MultipartiteQuadrilateralRamseyUpper p k (k * k / (p - 1) + k + 1) := by
  have hp1 : 0 < p - 1 := by omega
  have hdiv := Nat.div_add_mod (k * k) (p - 1)
  have hmod := Nat.mod_lt (k * k) hp1
  generalize k * k / (p - 1) = q at hdiv ⊢
  generalize (k * k) % (p - 1) = rem at hdiv hmod
  have hn : 0 < q + k + 1 := by omega
  have hkn : k ≤ q + k + 1 := by omega
  refine upper_of_allColorClaw hp hk hn ?_
  have hbal := mul_sqSub_balancedSum_ge hk hkn
  have hn_sub_k : q + k + 1 - k = q + 1 := by omega
  have hpmul : k * k + 1 ≤ (p - 1) * (q + k + 1 - k) := by
    rw [hn_sub_k]
    have : (p - 1) * (q + 1) = (p - 1) * q + (p - 1) := by ring
    omega
  have hstep1 : (k * k + 1) * (q + k + 1) ≤ ((p - 1) * (q + k + 1 - k)) * (q + k + 1) :=
    Nat.mul_le_mul_right (q + k + 1) hpmul
  have hstep2 : (p - 1) * ((q + k + 1) * (q + k + 1 - k)) ≤
      (p - 1) * (k * balancedSum sqSub (q + k + 1) k) :=
    Nat.mul_le_mul_left (p - 1) hbal
  have hstrict_mul : k * (k * (q + k + 1 - 1)) <
      k * ((p - 1) * balancedSum sqSub (q + k + 1) k) := by
    have hr1 : ((p - 1) * (q + k + 1 - k)) * (q + k + 1) =
        (p - 1) * ((q + k + 1) * (q + k + 1 - k)) := by ring
    have hr2 : (p - 1) * (k * balancedSum sqSub (q + k + 1) k) =
        k * ((p - 1) * balancedSum sqSub (q + k + 1) k) := by ring
    have hr3 : (k * k + 1) * (q + k + 1) =
        k * (k * (q + k)) + k * k + q + k + 1 := by ring
    have hn1 : q + k + 1 - 1 = q + k := by omega
    rw [hn1]
    omega
  exact Nat.lt_of_mul_lt_mul_left hstrict_mul

/-- Dybizbański–Rowshan Theorem 4.1 extended by monotonicity to all `p ≥ 3` and `k ≥ 2`:
`r_p(C_4, k) ≤ ⌊(k + 1)^2 / 2⌋ - 1`. -/
theorem upper_threeParts_quadratic {p k : ℕ} (hp : 3 ≤ p) (hk : 2 ≤ k) :
    MultipartiteQuadrilateralRamseyUpper p k ((k + 1) * (k + 1) / 2 - 1) := by
  refine MultipartiteQuadrilateralRamseyUpper.mono_partCount hp ?_
  rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
  · by_cases hk2 : k = 2
    · subst hk2
      exact upper_of_singleColorAllPartClaw (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t + 4 := ⟨(k - 4) / 2, by omega⟩
      have hn_eq : (2 * t + 4 + 1) * (2 * t + 4 + 1) / 2 - 1 = 2 * t * t + 10 * t + 11 := by
        have hsq : (2 * t + 4 + 1) * (2 * t + 4 + 1) =
            2 * (2 * t * t + 10 * t + 12) + 1 := by ring
        rw [hsq, div_eq_of_eq_mul_add (by decide : 0 < 2) (by decide : 1 < 2) rfl]
        omega
      rw [hn_eq]
      let n := 2 * t * t + 10 * t + 11
      refine upper_of_singleColorAllPartClaw (by decide) (by omega) (by omega) ?_
      have hhalf : 3 * (3 - 1) * n * n / 2 = 3 * n * n := by
        have : 3 * (3 - 1) * n * n = 2 * (3 * n * n) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [hhalf]
      let qE := 3 * (t + 3) * (2 * t * t + 10 * t + 10) + 1
      have hdivE : (3 * n * n + (2 * t + 4) - 1) / (2 * t + 4) = qE := by
        refine div_eq_of_eq_mul_add (by omega) (by omega : 2 < 2 * t + 4) ?_
        dsimp [n, qE]
        ring
      rw [hdivE]
      have hcnt : 3 * (3 - 1) * n = 12 * t * t + 60 * t + 66 := by dsimp [n]; ring
      rw [hcnt]
      let r := 12 * t * t + 54 * t + 50
      have hr_lt : r < 12 * t * t + 60 * t + 66 := by dsimp [r]; omega
      have h2qE : 2 * qE = (12 * t * t + 60 * t + 66) * (t + 2) + r := by
        dsimp [qE, r]
        ring
      have hdivB : (2 * qE) / (12 * t * t + 60 * t + 66) = t + 2 :=
        div_eq_of_eq_mul_add (by omega) hr_lt h2qE
      have hmodB : (2 * qE) % (12 * t * t + 60 * t + 66) = r :=
        mod_eq_of_eq_mul_add hr_lt h2qE
      dsimp [balancedSum]
      rw [hdivB, hmodB]
      have hrem_sub : 12 * t * t + 60 * t + 66 - r = 6 * t + 16 := by dsimp [r]; omega
      rw [hrem_sub]
      dsimp [sqSub, r, n]
      have hid : (12 * t * t + 54 * t + 50) * ((t + 2 + 1) * (t + 2)) +
          (6 * t + 16) * ((t + 2) * (t + 1)) =
          3 * ((2 * t * t + 10 * t + 11) * (2 * t * t + 10 * t + 10)) + (4 * t + 2) := by ring
      omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 3 := ⟨(k - 3) / 2, by omega⟩
    have hn_eq : (2 * m + 3 + 1) * (2 * m + 3 + 1) / 2 - 1 = 2 * m * m + 8 * m + 7 := by
      have hsq : (2 * m + 3 + 1) * (2 * m + 3 + 1) = 2 * (2 * m * m + 8 * m + 8) := by ring
      rw [hsq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      omega
    rw [hn_eq]
    let n := 2 * m * m + 8 * m + 7
    refine upper_of_allColorClaw (by decide) (by omega) (by omega) ?_
    have hn_div_eq : n = (2 * m + 3) * (m + 2) + (m + 1) := by dsimp [n]; ring
    have hr_lt : m + 1 < 2 * m + 3 := by omega
    have hdiv : n / (2 * m + 3) = m + 2 := div_eq_of_eq_mul_add (by omega) hr_lt hn_div_eq
    have hmod : n % (2 * m + 3) = m + 1 := mod_eq_of_eq_mul_add hr_lt hn_div_eq
    dsimp [balancedSum]
    rw [hdiv, hmod]
    have hsub1 : 2 * m + 3 - (m + 1) = m + 2 := by omega
    rw [hsub1]
    dsimp [sqSub, n]
    have hid : (3 - 1) * ((m + 1) * ((m + 2 + 1) * (m + 2)) + (m + 2) * ((m + 2) * (m + 1))) =
        (2 * m + 3) * (2 * m * m + 8 * m + 6) + (2 * m + 2) := by ring
    omega

/-- Every balanced multipartite quadrilateral Ramsey number `r_p(C_4, k)` with `p ≥ 2` and `k ≥ 1`
exists as a well-defined positive integer. -/
theorem multipartiteQuadrilateralRamsey_exists {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    ∃ n : ℕ, MultipartiteQuadrilateralRamseyExact p k n := by
  classical
  have hex : ∃ n : ℕ, MultipartiteQuadrilateralRamseyUpper p k n :=
    ⟨k * k / (p - 1) + k + 1, upper_closedForm_allParts hp hk⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ _ hlt => Nat.find_min hex hlt⟩

end TruthMines.MultipartiteQuadrilateralRamsey
