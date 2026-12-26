module

public import TruthMines.Results.BermondThomassenDisjointCycles.ThreeDisjointCycles
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.FiniteDimension


/-!
# Fractional Cycle Packing Lower Bound and Bounded-Incidence Cycle Distributions

Self-contained Lean 4 proof of the fractional cycle packing and cycle-distribution theorems
(Bang-Jensen, Wang, and Wang, `arXiv:2610.11517`, Lemma 5.1, Theorem 5.2, and LP minimax duality):

* `two_mul_sum_ge_of_fractionalFVS`: in every nonempty finite simple loopless digraph `D` with
  minimum out-degree at least `δ`, every fractional feedback vertex set `y : V → ℝ` (`y ≥ 0` and
  `∑_{v ∈ C} y v ≥ 1` on every directed cycle `C`) satisfies `δ ≤ 2 * ∑_v y v`, proved via
  discrete sorted-endpoint interval telescoping for the directed shortest-path ball boundary.
* `exists_cycle_distribution_le_two_div`: by geometric Hahn–Banach separation on the finite-dimensional
  space `V → ℝ`, whenever `δ ≥ 1` and `∀ v, δ ≤ D.outDegree v`, there exists a probability
  distribution `P` supported on vertex sets of directed cycles of `D` such that every vertex `v` has
  cycle-incidence probability at most `2 / (δ : ℝ)`.
-/

@[expose] public section

namespace TruthMines.Results.BermondThomassenDisjointCycles

open scoped BigOperators
open Classical

/-! ### Vertex-weighted walk lengths and finite shortest-path distances -/

/-- The `y`-length of a directed walk starting at `u` with target list `l`, where each arc `p → q`
has length `y p`. -/
private def walkWeight {V : Type*} (y : V → ℝ) : V → List V → ℝ
  | _, [] => 0
  | u, w :: l => y u + walkWeight y w l

private theorem walkWeight_nonneg {V : Type*} {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) :
    ∀ (u : V) (l : List V), 0 ≤ walkWeight y u l
  | _, [] => le_refl 0
  | u, w :: l => add_nonneg (hy u) (walkWeight_nonneg hy w l)

private theorem walkWeight_append {V : Type*} {D : Digraph V} (y : V → ℝ) :
    ∀ {u v : V} {l₁ l₂ : List V},
      D.IsWalk u v l₁ →
      walkWeight y u (l₁ ++ l₂) = walkWeight y u l₁ + walkWeight y v l₂
  | u, v, [], l₂, h₁ => by
    simp only [Digraph.IsWalk] at h₁
    subst h₁
    simp [walkWeight]
  | u, v, x :: rest, l₂, ⟨_, hrest⟩ => by
    simp only [List.cons_append, walkWeight]
    rw [walkWeight_append y hrest, add_assoc]

private theorem exists_nodup_subwalk_le_weight {V : Type*} [DecidableEq V] {D : Digraph V}
    {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) :
    ∀ {m : ℕ} {a b : V} {l : List V}, l.length ≤ m → D.IsWalk a b l →
      ∃ l' : List V,
        D.IsWalk a b l' ∧ (a :: l').Nodup ∧
        (∀ z ∈ a :: l', z ∈ a :: l) ∧ walkWeight y a l' ≤ walkWeight y a l
  | 0, a, b, l, hlen, hw => by
    cases l with
    | nil =>
      simp only [Digraph.IsWalk] at hw; subst hw
      exact ⟨[], rfl, List.nodup_singleton a, fun _ h => h, le_refl _⟩
    | cons _ _ => simp at hlen
  | m + 1, a, b, [], _, hw => by
    simp only [Digraph.IsWalk] at hw; subst hw
    exact ⟨[], rfl, List.nodup_singleton a, fun _ h => h, le_refl _⟩
  | m + 1, a, b, w :: rest, hlen, hw => by
    by_cases ha : a ∈ w :: rest
    · obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem ha
      have heq_w : w :: rest = (l₁ ++ [a]) ++ l₂ := by simpa [List.append_assoc] using hsplit
      have hfull : D.IsWalk a b ((l₁ ++ [a]) ++ l₂) := by rwa [heq_w] at hw
      obtain ⟨mid, hw₁, hw₂⟩ := hfull.split
      have hmid : mid = a := by
        have hlast := hw₁.getLast_eq (by simp)
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil a [])] at hlast
        simpa using hlast.symm
      rw [hmid] at hw₁ hw₂
      have hlen₂ : l₂.length ≤ m := by
        have := congrArg List.length hsplit
        simp only [List.length_cons, List.length_append] at this hlen; omega
      obtain ⟨l', hw', hnd', hsub', hle'⟩ := exists_nodup_subwalk_le_weight hy hlen₂ hw₂
      refine ⟨l', hw', hnd', fun z hz => ?_, hle'.trans ?_⟩
      · rcases List.mem_cons.mp (hsub' z hz) with rfl | hzl₂
        · exact List.mem_cons_self ..
        · refine List.mem_cons_of_mem a ?_
          rw [hsplit]
          exact List.mem_append_right _ (List.mem_cons_of_mem a hzl₂)
      · rw [heq_w, walkWeight_append y hw₁]
        linarith [walkWeight_nonneg hy a (l₁ ++ [a])]
    · have hlen_rest : rest.length ≤ m := by simp at hlen; omega
      obtain ⟨l', hw', hnd', hsub', hle'⟩ := exists_nodup_subwalk_le_weight hy hlen_rest hw.2
      have ha_not : a ∉ w :: l' := fun h => ha (hsub' a h)
      refine ⟨w :: l', ⟨hw.1, hw'⟩, List.nodup_cons.mpr ⟨ha_not, hnd'⟩, fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (hsub' z hz')
      · simp only [walkWeight]
        linarith

private theorem walkWeight_append_singleton_eq_sum {V : Type*} [DecidableEq V]
    (y : V → ℝ) (endV : V) :
    ∀ (s : List V) (cur : V),
      (cur :: s).Nodup →
      walkWeight y cur (s ++ [endV]) = ∑ v ∈ (cur :: s).toFinset, y v
  | [], cur, _ => by simp [walkWeight]
  | w :: rest, cur, hnd => by
    rw [List.nodup_cons] at hnd
    have hnot_tf : cur ∉ (w :: rest).toFinset := by simpa using hnd.1
    simp only [List.cons_append, walkWeight, walkWeight_append_singleton_eq_sum y endV rest w hnd.2]
    rw [List.toFinset_cons (a := cur), Finset.sum_insert hnot_tf, List.toFinset_cons]

private theorem one_le_walkWeight_of_closedWalk {V : Type*} [DecidableEq V] {D : Digraph V}
    {y : V → ℝ} (hy_nonneg : ∀ v, 0 ≤ y v)
    (hy_fvs : ∀ c : List V, D.IsCycle c → (1 : ℝ) ≤ ∑ v ∈ c.toFinset, y v) :
    ∀ {m : ℕ} {a : V} {l : List V},
      l.length ≤ m → l ≠ [] → D.IsWalk a a l → (1 : ℝ) ≤ walkWeight y a l
  | 0, _, l, hlen, hne, _ => by cases l with | nil => exact absurd rfl hne | cons _ _ => simp at hlen
  | m + 1, a, l, hlen, hne, hw => by
    have hlast := hw.getLast_eq hne
    let init := l.dropLast
    have hl_eq : init ++ [a] = l := by
      rw [← hlast]; exact List.dropLast_append_getLast hne
    by_cases hnd : (a :: init).Nodup
    · have hcyc : D.IsCycle (a :: init) := ⟨hnd, by rwa [hl_eq]⟩
      rw [← hl_eq, walkWeight_append_singleton_eq_sum y a init a hnd]
      exact hy_fvs (a :: init) hcyc
    · -- `(a :: init)` has a repeated vertex!
      rw [List.nodup_cons] at hnd
      push Not at hnd
      by_cases ha_in : a ∈ init
      · obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem ha_in
        -- `l = init ++ [a] = (l₁ ++ [a]) ++ (l₂ ++ [a])`
        have hl_split : l = (l₁ ++ [a]) ++ (l₂ ++ [a]) := by
          rw [← hl_eq, hsplit]; simp [List.append_assoc]
        have hw_split : D.IsWalk a a ((l₁ ++ [a]) ++ (l₂ ++ [a])) := by rwa [← hl_split]
        obtain ⟨mid, hw₁, hw₂⟩ := hw_split.split
        have hmid : mid = a := by
          have hl1 := hw₁.getLast_eq (by simp)
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil a [])] at hl1
          simpa using hl1.symm
        rw [hmid] at hw₁ hw₂
        have hlen₁ : (l₁ ++ [a]).length ≤ m := by
          have := congrArg List.length hl_split
          simp only [List.length_append, List.length_cons, List.length_nil] at this hlen ⊢
          omega
        have h1 := one_le_walkWeight_of_closedWalk hy_nonneg hy_fvs hlen₁ (by simp) hw₁
        rw [hl_split, walkWeight_append y hw₁]
        linarith [walkWeight_nonneg hy_nonneg a (l₂ ++ [a])]
      · have hnot_nd_init : ¬ init.Nodup := hnd ha_in
        -- Rotate closed walk by 1 step: `init = w :: rest`, so `l = w :: (rest ++ [a])`,
        -- giving closed walk `w →* w` along `rest ++ [a, w]`? No: find duplicate inside `init`!
        -- Even simpler: find `l₁, z, l₂, l₃` with `init = l₁ ++ z :: l₂ ++ z :: l₃`!
        have hex_dup : ∀ (s : List V), ¬ s.Nodup →
            ∃ p₁ p₂ p₃ : List V, ∃ z : V, s = p₁ ++ z :: p₂ ++ z :: p₃ := by
          intro s
          induction s with
          | nil => intro h; exact False.elim (h List.nodup_nil)
          | cons z rest ih =>
            intro h
            rw [List.nodup_cons] at h
            by_cases hz : z ∈ rest
            · obtain ⟨p₂, p₃, hs⟩ := List.append_of_mem hz
              exact ⟨[], p₂, p₃, z, by simp [hs]⟩
            · have hnot_rest : ¬ rest.Nodup := fun hr => h ⟨hz, hr⟩
              obtain ⟨p₁, p₂, p₃, z', hs⟩ := ih hnot_rest
              exact ⟨z :: p₁, p₂, p₃, z', by simp [hs]⟩
        obtain ⟨p₁, p₂, p₃, z, hinit_eq⟩ := hex_dup init hnot_nd_init
        have hl_split : l = ((p₁ ++ [z]) ++ (p₂ ++ [z])) ++ (p₃ ++ [a]) := by
          rw [← hl_eq, hinit_eq]; simp [List.append_assoc]
        have hw_s1 : D.IsWalk a a (((p₁ ++ [z]) ++ (p₂ ++ [z])) ++ (p₃ ++ [a])) := by
          rwa [← hl_split]
        obtain ⟨m₂, hw_12, hw₃⟩ := hw_s1.split
        obtain ⟨m₁, hw₁, hw₂⟩ := hw_12.split
        have hm₁ : m₁ = z := by
          have hl1 := hw₁.getLast_eq (by simp)
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil z [])] at hl1
          simpa using hl1.symm
        have hm₂ : m₂ = z := by
          have hl2 := hw₂.getLast_eq (by simp)
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil z [])] at hl2
          simpa using hl2.symm
        rw [hm₁] at hw₁ hw₂
        rw [hm₂] at hw₂ hw₃
        have hlen₂ : (p₂ ++ [z]).length ≤ m := by
          have := congrArg List.length hl_split
          simp only [List.length_append, List.length_cons, List.length_nil] at this hlen ⊢
          omega
        have h1 := one_le_walkWeight_of_closedWalk hy_nonneg hy_fvs hlen₂ (by simp) hw₂
        rw [hl_split, walkWeight_append y (hw₁.append hw₂), walkWeight_append y hw₁]
        linarith [walkWeight_nonneg hy_nonneg a (p₁ ++ [z]),
                  walkWeight_nonneg hy_nonneg z (p₃ ++ [a])]

/-! ### Piecewise-constant interval telescoping and the directed ball-boundary lemma -/

private noncomputable def insertSortedReal (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | h :: rest =>
    if x < h then x :: h :: rest
    else if x = h then h :: rest
    else h :: insertSortedReal x rest

private theorem mem_insertSortedReal (x z : ℝ) :
    ∀ l : List ℝ, z ∈ insertSortedReal x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertSortedReal]
  | h :: rest => by
    simp only [insertSortedReal]
    split_ifs with hlt heq
    · simp
    · subst heq; simp
    · simp only [List.mem_cons, mem_insertSortedReal x z rest]; tauto

private theorem pairwise_lt_insertSortedReal (x : ℝ) :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) → (insertSortedReal x l).Pairwise (· < ·)
  | [], _ => List.Pairwise.cons (fun _ h => False.elim (List.not_mem_nil h)) List.Pairwise.nil
  | h :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    simp only [insertSortedReal]
    split_ifs with hlt heq
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hlt
      · exact hlt.trans (hpw.1 z hz')
    · exact List.pairwise_cons.mpr hpw
    · have hgt : h < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, pairwise_lt_insertSortedReal x hpw.2⟩
      rcases (mem_insertSortedReal x z rest).mp hz with rfl | hz'
      · exact hgt
      · exact hpw.1 z hz'

private def adjIntervals : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [_] => []
  | t₁ :: t₂ :: rest => (t₁, t₂) :: adjIntervals (t₂ :: rest)

private theorem adjIntervals_pos :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) → ∀ p ∈ adjIntervals l, p.1 < p.2
  | [], _, _, hp => False.elim (List.not_mem_nil hp)
  | [_], _, _, hp => False.elim (List.not_mem_nil hp)
  | t₁ :: t₂ :: rest, hpw, p, hp => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hpw.1 t₂ (List.mem_cons_self ..)
    · exact adjIntervals_pos hpw.2 p hp'

private theorem adjIntervals_bounds {lo hi : ℝ} :
    ∀ {l : List ℝ}, (∀ x ∈ l, lo ≤ x ∧ x ≤ hi) →
      ∀ p ∈ adjIntervals l, lo ≤ p.1 ∧ p.2 ≤ hi
  | [], _, _, hp => False.elim (List.not_mem_nil hp)
  | [_], _, _, hp => False.elim (List.not_mem_nil hp)
  | t₁ :: t₂ :: rest, hb, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨(hb t₁ (List.mem_cons_self ..)).1,
             (hb t₂ (List.mem_cons_of_mem t₁ (List.mem_cons_self ..))).2⟩
    · exact adjIntervals_bounds (fun x hx => hb x (List.mem_cons_of_mem t₁ hx)) p hp'

private theorem sum_indicator_adjIntervals :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) →
      ∀ {L R : ℝ}, L ∈ l → R ∈ l → L ≤ R →
        ((adjIntervals l).map (fun p =>
          if L ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < R then p.2 - p.1 else 0)).sum = R - L
  | [], _, _, _, hL, _, _ => False.elim (List.not_mem_nil hL)
  | [t], _, L, R, hL, hR, _ => by
    simp only [List.mem_singleton] at hL hR
    subst hL hR; simp [adjIntervals]
  | t₁ :: t₂ :: rest, hpw, L, R, hL, hR, hLR => by
    rw [List.pairwise_cons] at hpw
    have ht12 : t₁ < t₂ := hpw.1 t₂ (List.mem_cons_self ..)
    have hgt_t1 : ∀ z ∈ t₂ :: rest, t₁ < z := hpw.1
    have hge_t2 : ∀ z ∈ t₂ :: rest, t₂ ≤ z := by
      intro z hz
      rcases List.mem_cons.mp hz with hzeq | hz'
      · exact le_of_eq hzeq.symm
      · exact le_of_lt ((List.pairwise_cons.mp hpw.2).1 z hz')
    have hp1_mem : ∀ {s : List ℝ}, ∀ q ∈ adjIntervals s, q.1 ∈ s := by
      intro s; induction s with
      | nil => intro _ h; exact False.elim (List.not_mem_nil h)
      | cons a tl ih =>
        cases tl with
        | nil => intro _ h; exact False.elim (List.not_mem_nil h)
        | cons b tl' =>
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem a (ih q hq')
    simp only [adjIntervals, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hR with hR_eq | hR'
    · have hL_eq : L = t₁ := by
        rcases List.mem_cons.mp hL with hL_eq | hL'
        · exact hL_eq
        · linarith [hgt_t1 L hL']
      rw [hL_eq, hR_eq]
      have hfirst : ¬ (t₁ ≤ (t₁ + t₂) / 2 ∧ (t₁ + t₂) / 2 < t₁) := fun h => by linarith [h.1, h.2]
      have hzero_rest : ((adjIntervals (t₂ :: rest)).map (fun p =>
          if t₁ ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < t₁ then p.2 - p.1 else 0)).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        rw [List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have hp_lt := adjIntervals_pos hpw.2 p hp
        have ht2_p1 : t₂ ≤ p.1 := hge_t2 p.1 (hp1_mem p hp)
        split_ifs with h
        · linarith [h.2]
        · rfl
      rw [hzero_rest]
      simp only [hfirst, ↓reduceIte]
      ring
    · have ht2_le_R : t₂ ≤ R := hge_t2 R hR'
      rcases List.mem_cons.mp hL with hL_eq | hL'
      · rw [hL_eq]
        have hfirst : t₁ ≤ (t₁ + t₂) / 2 ∧ (t₁ + t₂) / 2 < R := by constructor <;> linarith
        have hcongr : (adjIntervals (t₂ :: rest)).map (fun p =>
            if t₁ ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < R then p.2 - p.1 else 0) =
            (adjIntervals (t₂ :: rest)).map (fun p =>
            if t₂ ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < R then p.2 - p.1 else 0) := by
          refine List.map_congr_left fun p hp => ?_
          have hp_lt := adjIntervals_pos hpw.2 p hp
          have ht2_p1 : t₂ ≤ p.1 := hge_t2 p.1 (hp1_mem p hp)
          have hiff : (t₁ ≤ (p.1 + p.2) / 2) ↔ (t₂ ≤ (p.1 + p.2) / 2) := by
            constructor <;> intro _ <;> linarith
          simp only [hiff]
        rw [hcongr, sum_indicator_adjIntervals hpw.2 (List.mem_cons_self ..) hR' ht2_le_R]
        simp only [hfirst.1, hfirst.2, and_self, ↓reduceIte]
        ring
      · have ht2_le_L : t₂ ≤ L := hge_t2 L hL'
        have hfirst : ¬ (L ≤ (t₁ + t₂) / 2 ∧ (t₁ + t₂) / 2 < R) := fun h => by linarith [h.1]
        rw [sum_indicator_adjIntervals hpw.2 hL' hR' hLR]
        simp only [hfirst, ↓reduceIte]
        ring

private theorem list_sum_finset_sum {α β : Type*} (l : List α) (s : Finset β) (f : α → β → ℝ) :
    (l.map (fun a => ∑ b ∈ s, f a b)).sum = ∑ b ∈ s, (l.map (fun a => f a b)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih, Finset.sum_add_distrib]

private theorem exists_le_of_weighted_list_sum_le {α : Type*} :
    ∀ {l : List α} {w f : α → ℝ} {C : ℝ},
      l ≠ [] → (∀ a ∈ l, 0 < w a) →
      (l.map (fun a => w a * f a)).sum ≤ (l.map (fun a => w a * C)).sum →
      ∃ a ∈ l, f a ≤ C
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | a :: rest, w, f, C, hne, hw, hsum => by
    by_contra hall
    push Not at hall
    have hstrict : ((a :: rest).map (fun x => w x * C)).sum <
        ((a :: rest).map (fun x => w x * f x)).sum := by
      clear hne hsum
      induction rest generalizing a with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact mul_lt_mul_of_pos_left (hall a (List.mem_cons_self ..)) (hw a (List.mem_cons_self ..))
      | cons b tl ih =>
        have ha_lt : w a * C < w a * f a :=
          mul_lt_mul_of_pos_left (hall a (List.mem_cons_self ..)) (hw a (List.mem_cons_self ..))
        have htl_lt := ih (a := b)
          (fun x hx => hw x (List.mem_cons_of_mem a hx))
          (fun x hx => hall x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons] at htl_lt ⊢
        linarith
    linarith

private def listsLe {V : Type*} [Fintype V] [DecidableEq V] : ℕ → Finset (List V)
  | 0 => {[]}
  | m + 1 =>
    insert [] (Finset.univ.biUnion (fun x : V => (listsLe m).image (List.cons x)))

private theorem mem_listsLe_of_length_le {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ {m : ℕ} {l : List V}, l.length ≤ m → l ∈ listsLe (V := V) m
  | 0, l, hlen => by
    cases l with
    | nil => simp [listsLe]
    | cons _ _ => simp at hlen
  | m + 1, [], _ => by simp [listsLe]
  | m + 1, x :: rest, hlen => by
    simp only [listsLe, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    refine Or.inr ⟨x, rest, mem_listsLe_of_length_le (by simp at hlen; omega), rfl⟩

/-- Directed shortest-path ball boundary lemma (Bang-Jensen–Wang–Wang Lemma 5.1, formalized via
finite sorted-endpoint interval telescoping with zero measure-theory dependencies). -/
private theorem exists_small_boundary_ball {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hcard2 : 2 ≤ Fintype.card V)
    (hstrong : ∀ a b : V, ∃ l : List V, D.IsWalk a b l)
    (y : V → ℝ) (hy_pos : ∀ v : V, 0 < y v) (hy_half : ∀ v : V, y v < 1 / 2)
    (hy_fvs : ∀ c : List V, D.IsCycle c → (1 : ℝ) ≤ ∑ v ∈ c.toFinset, y v) :
    ∃ U S : Finset V,
      U.Nonempty ∧ U.card < Fintype.card V ∧ Disjoint U S ∧
      (∀ u ∈ U, ∀ w : V, D.Adj u w → w ∈ U ∪ S) ∧
      (S.card : ℝ) ≤ 2 * ∑ v ∈ Finset.univ \ U, y v := by
  have hy_nn : ∀ v : V, 0 ≤ y v := fun v => le_of_lt (hy_pos v)
  let validWalks : V → V → Finset (List V) := fun a v =>
    (listsLe (Fintype.card V)).filter (fun l => D.IsWalk a v l)
  have hvw_ne : ∀ a v : V, (validWalks a v).Nonempty := by
    intro a v
    obtain ⟨l₀, hl₀⟩ := hstrong a v
    obtain ⟨l', hw', hnd', _, _⟩ := exists_nodup_subwalk_le_weight hy_nn (le_refl l₀.length) hl₀
    have hlen' : l'.length ≤ Fintype.card V := by
      have hcard_le : (a :: l').length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hnd']; exact Finset.card_le_univ _
      simp at hcard_le; omega
    exact ⟨l', Finset.mem_filter.mpr ⟨mem_listsLe_of_length_le hlen', hw'⟩⟩
  let dist : V → V → ℝ := fun a v => (validWalks a v).inf' (hvw_ne a v) (walkWeight y a)
  have dist_le_of_walk : ∀ a v : V, ∀ l : List V, D.IsWalk a v l → dist a v ≤ walkWeight y a l := by
    intro a v l hw
    obtain ⟨l', hw', hnd', _, hle'⟩ := exists_nodup_subwalk_le_weight hy_nn (le_refl l.length) hw
    have hlen' : l'.length ≤ Fintype.card V := by
      have hcard_le : (a :: l').length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hnd']; exact Finset.card_le_univ _
      simp at hcard_le; omega
    have hmem' : l' ∈ validWalks a v := Finset.mem_filter.mpr ⟨mem_listsLe_of_length_le hlen', hw'⟩
    exact (Finset.inf'_le (walkWeight y a) hmem').trans hle'
  have exists_walk_dist : ∀ a v : V, ∃ l : List V, D.IsWalk a v l ∧ walkWeight y a l = dist a v := by
    intro a v
    obtain ⟨l, hl_mem, hl_eq⟩ := Finset.exists_mem_eq_inf' (hvw_ne a v) (walkWeight y a)
    exact ⟨l, (Finset.mem_filter.mp hl_mem).2, hl_eq.symm⟩
  have dist_self : ∀ a : V, dist a a = 0 := by
    intro a
    apply le_antisymm
    · simpa [walkWeight] using dist_le_of_walk a a [] rfl
    · obtain ⟨l, _, hleq⟩ := exists_walk_dist a a
      rw [← hleq]; exact walkWeight_nonneg hy_nn a l
  have ya_le_dist_of_ne : ∀ a v : V, v ≠ a → y a ≤ dist a v := by
    intro a v hne
    obtain ⟨l, hw, hleq⟩ := exists_walk_dist a v
    rw [← hleq]
    cases l with
    | nil => simp only [Digraph.IsWalk] at hw; exact absurd hw.symm hne
    | cons w rest =>
      simp only [walkWeight]
      linarith [walkWeight_nonneg hy_nn w rest]
  have dist_triangle_step : ∀ a v w : V, D.Adj v w → dist a w ≤ dist a v + y v := by
    intro a v w hvw
    obtain ⟨l, hw, hleq⟩ := exists_walk_dist a v
    have hw2 : D.IsWalk a w (l ++ [w]) := hw.append ⟨hvw, rfl⟩
    have hle := dist_le_of_walk a w (l ++ [w]) hw2
    rw [walkWeight_append y hw] at hle
    simp only [walkWeight, add_zero, hleq] at hle
    exact hle
  let B : V → Finset V := fun a => Finset.univ.filter (fun v => dist a v < 1 / 2)
  have hmutual : ∀ a v : V, v ∈ (B a).erase a → a ∉ B v := by
    intro a v hv h_aBv
    have hne : v ≠ a := (Finset.mem_erase.mp hv).1
    have hd_av : dist a v < 1 / 2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
    have hd_va : dist v a < 1 / 2 := (Finset.mem_filter.mp h_aBv).2
    obtain ⟨l₁, hw₁, heq₁⟩ := exists_walk_dist a v
    obtain ⟨l₂, hw₂, heq₂⟩ := exists_walk_dist v a
    have hl₂_ne : l₂ ≠ [] := by
      rintro rfl; simp only [Digraph.IsWalk] at hw₂; exact hne hw₂
    have hne_12 : l₁ ++ l₂ ≠ [] := by simp [hl₂_ne]
    have hclosed := hw₁.append hw₂
    have h1 := one_le_walkWeight_of_closedWalk hy_nn hy_fvs (le_refl _) hne_12 hclosed
    rw [walkWeight_append y hw₁, heq₁, heq₂] at h1
    linarith
  -- Average over roots `a : V` with weights `y a > 0`
  have hsum_roots :
      ∑ a : V, y a * (∑ v ∈ (B a).erase a, y v * (1 - 2 * y v)) ≤
      ∑ a : V, y a * (1 - 2 * y a) * (∑ v ∈ Finset.univ \ B a, y v) := by
    calc
      ∑ a : V, y a * (∑ v ∈ (B a).erase a, y v * (1 - 2 * y v))
          = ∑ a : V, ∑ v : V,
              if v ∈ (B a).erase a then y a * (y v * (1 - 2 * y v)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v; simp
      _ = ∑ v : V, ∑ a : V,
            if v ∈ (B a).erase a then y a * (y v * (1 - 2 * y v)) else 0 := Finset.sum_comm
      _ ≤ ∑ v : V, y v * (1 - 2 * y v) * (∑ a ∈ Finset.univ \ B v, y a) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [Finset.mul_sum]
        calc
          (∑ a : V, if v ∈ (B a).erase a then y a * (y v * (1 - 2 * y v)) else 0)
              = ∑ a ∈ Finset.univ.filter (fun a => v ∈ (B a).erase a),
                  y v * (1 - 2 * y v) * y a := by
            rw [← Finset.sum_filter]
            exact Finset.sum_congr rfl (fun a _ => by ring)
          _ ≤ ∑ a ∈ Finset.univ \ B v, y v * (1 - 2 * y v) * y a := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro a ha
              have hvBa := (Finset.mem_filter.mp ha).2
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hmutual a v hvBa⟩
            · intro a _ _
              have hpos_v : 0 < 1 - 2 * y v := by linarith [hy_half v]
              positivity [hy_pos v, hy_pos a]
      _ = ∑ a : V, y a * (1 - 2 * y a) * (∑ v ∈ Finset.univ \ B a, y v) := rfl
  have hex_root : ∃ a : V,
      ∑ v ∈ (B a).erase a, y v * (1 - 2 * y v) ≤
      (1 - 2 * y a) * (∑ v ∈ Finset.univ \ B a, y v) := by
    by_contra hall
    push Not at hall
    have hlt_all : ∀ a ∈ (Finset.univ : Finset V),
        y a * (1 - 2 * y a) * (∑ v ∈ Finset.univ \ B a, y v) <
        y a * (∑ v ∈ (B a).erase a, y v * (1 - 2 * y v)) := by
      intro a _
      have := mul_lt_mul_of_pos_left (hall a) (hy_pos a)
      linarith
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt_all
    linarith
  obtain ⟨a, ha_est⟩ := hex_root
  -- Show `Finset.univ \ B a` is nonempty (`a` has at least one out-neighbor `w ≠ a` in `B a`)
  have hex_notBa : ∃ z₀ : V, z₀ ∉ B a := by
    have hex_ne : ∃ z : V, z ≠ a := by
      have hlt_card : ({a} : Finset V).card < (Finset.univ : Finset V).card := by
        simp; exact hcard2
      obtain ⟨z, _, hza⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      exact ⟨z, by simpa using hza⟩
    obtain ⟨z₁, hz₁_ne⟩ := hex_ne
    obtain ⟨l₁, hwl₁⟩ := hstrong a z₁
    cases l₁ with
    | nil => simp only [Digraph.IsWalk] at hwl₁; exact absurd hwl₁.symm hz₁_ne
    | cons w₀ _ =>
      have haw₀ : D.Adj a w₀ := hwl₁.1
      have hw₀_ne : w₀ ≠ a := fun h => D.loopless a (h ▸ haw₀)
      have hdw₀ : dist a w₀ < 1 / 2 := by
        have := dist_triangle_step a a w₀ haw₀
        rw [dist_self a, zero_add] at this
        exact lt_of_le_of_lt this (hy_half a)
      have hw₀_mem : w₀ ∈ (B a).erase a :=
        Finset.mem_erase.mpr ⟨hw₀_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hdw₀⟩⟩
      have hterm_pos : 0 < y w₀ * (1 - 2 * y w₀) :=
        mul_pos (hy_pos w₀) (by linarith [hy_half w₀])
      have hlhs_pos : 0 < ∑ v ∈ (B a).erase a, y v * (1 - 2 * y v) := by
        have hsub : ({w₀} : Finset V) ⊆ (B a).erase a := Finset.singleton_subset_iff.mpr hw₀_mem
        have hnn : ∀ v ∈ (B a).erase a, v ∉ ({w₀} : Finset V) → 0 ≤ y v * (1 - 2 * y v) :=
          fun v _ _ => mul_nonneg (hy_nn v) (by linarith [hy_half v])
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
        rw [Finset.sum_singleton] at this
        exact lt_of_lt_of_le hterm_pos this
      have hrhs_pos : 0 < (1 - 2 * y a) * (∑ v ∈ Finset.univ \ B a, y v) :=
        lt_of_lt_of_le hlhs_pos ha_est
      by_contra h_empty
      push Not at h_empty
      have hsdiff_emp : Finset.univ \ B a = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun z hz => (Finset.mem_sdiff.mp hz).2 (h_empty z)
      rw [hsdiff_emp, Finset.sum_empty, mul_zero] at hrhs_pos
      linarith
  obtain ⟨z_out, hz_out⟩ := hex_notBa
  -- Build the sorted breakpoint grid in `[y a, 1 / 2]`
  let L_of : V → ℝ := fun v => dist a v
  let R_of : V → ℝ := fun v => min (dist a v + y v) (1 / 2)
  let rawPts : List ℝ :=
    (y a) :: (1 / 2) ::
      (((B a).erase a).toList.map L_of ++ ((B a).erase a).toList.map R_of)
  have hraw_bounds : ∀ x ∈ rawPts, y a ≤ x ∧ x ≤ 1 / 2 := by
    intro x hx
    simp only [rawPts, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList] at hx
    rcases hx with rfl | rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact ⟨le_refl _, le_of_lt (hy_half a)⟩
    · exact ⟨le_of_lt (hy_half a), le_refl _⟩
    · have hne : v ≠ a := (Finset.mem_erase.mp hv).1
      have hlt : dist a v < 1 / 2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
      exact ⟨ya_le_dist_of_ne a v hne, le_of_lt hlt⟩
    · have hne : v ≠ a := (Finset.mem_erase.mp hv).1
      have hya_d : y a ≤ dist a v := ya_le_dist_of_ne a v hne
      have hy_v : 0 < y v := hy_pos v
      have hya_half : y a < 1 / 2 := hy_half a
      refine ⟨le_min (by linarith) (le_of_lt hya_half), min_le_right _ _⟩
  let grid : List ℝ := rawPts.foldr insertSortedReal []
  have hgrid_mem : ∀ x : ℝ, x ∈ grid ↔ x ∈ rawPts := by
    have haux : ∀ s : List ℝ, ∀ x : ℝ, x ∈ s.foldr insertSortedReal [] ↔ x ∈ s := by
      intro s; induction s with
      | nil => simp
      | cons h tl ih => intro x; simp [mem_insertSortedReal, ih]
    exact haux rawPts
  have hgrid_pw : grid.Pairwise (· < ·) := by
    have haux : ∀ s : List ℝ, (s.foldr insertSortedReal []).Pairwise (· < ·) := by
      intro s; induction s with
      | nil => exact List.Pairwise.nil
      | cons h tl ih => exact pairwise_lt_insertSortedReal h ih
    exact haux rawPts
  have hgrid_bounds : ∀ x ∈ grid, y a ≤ x ∧ x ≤ 1 / 2 :=
    fun x hx => hraw_bounds x ((hgrid_mem x).mp hx)
  have hya_grid : y a ∈ grid := (hgrid_mem (y a)).mpr (by simp [rawPts])
  have hhalf_grid : (1 / 2 : ℝ) ∈ grid := (hgrid_mem (1 / 2)).mpr (by simp [rawPts])
  let ivs := adjIntervals grid
  have hiv_mid : ∀ p ∈ ivs, y a < (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < 1 / 2 := by
    intro p hp
    have hlt := adjIntervals_pos hgrid_pw p hp
    have hb := adjIntervals_bounds hgrid_bounds p hp
    constructor <;> linarith
  have hiv_total_len : (ivs.map (fun p => p.2 - p.1)).sum = 1 / 2 - y a := by
    have h1 := sum_indicator_adjIntervals hgrid_pw hya_grid hhalf_grid (le_of_lt (hy_half a))
    have hcongr : ivs.map (fun p =>
        if y a ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < 1 / 2 then p.2 - p.1 else 0) =
        ivs.map (fun p => p.2 - p.1) := by
      refine List.map_congr_left fun p hp => ?_
      have hm := hiv_mid p hp
      have hc : y a ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < 1 / 2 := ⟨le_of_lt hm.1, hm.2⟩
      simp only [hc.1, hc.2, and_self, ↓reduceIte]
    rwa [hcongr] at h1
  have hivs_ne : ivs ≠ [] := by
    intro heq
    rw [heq] at hiv_total_len
    simp only [List.map_nil, List.sum_nil] at hiv_total_len
    linarith [hy_half a]
  let S_at : ℝ → Finset V := fun t =>
    Finset.univ.filter (fun v => dist a v ≤ t ∧ t < dist a v + y v)
  let g_at : ℝ → ℝ := fun t => ((S_at t).card : ℝ) - 2 * ∑ v ∈ S_at t, y v
  have hg_eq : ∀ t : ℝ, y a < t → t < 1 / 2 →
      g_at t = ∑ v ∈ (B a).erase a,
        if L_of v ≤ t ∧ t < R_of v then (1 - 2 * y v) else 0 := by
    intro t hta hth
    have hS_sub : S_at t ⊆ (B a).erase a := by
      intro v hv
      obtain ⟨hd_le, hd_gt⟩ := (Finset.mem_filter.mp hv).2
      have hv_ne : v ≠ a := by
        rintro rfl
        rw [dist_self] at hd_gt; linarith
      exact Finset.mem_erase.mpr ⟨hv_ne,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, lt_of_le_of_lt hd_le hth⟩⟩
    have hS_filter : S_at t = ((B a).erase a).filter (fun v => L_of v ≤ t ∧ t < R_of v) := by
      ext v
      constructor
      · intro hv
        have hvB := hS_sub hv
        obtain ⟨hd_le, hd_gt⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨hvB, hd_le, lt_min hd_gt hth⟩
      · intro hv
        obtain ⟨_, hd_le, hmin_gt⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hd_le, lt_of_lt_of_le hmin_gt (min_le_left _ _)⟩
    have hcard_sum : ((S_at t).card : ℝ) = ∑ _v ∈ S_at t, (1 : ℝ) := by simp
    calc
      g_at t = (∑ _v ∈ S_at t, (1 : ℝ)) - 2 * (∑ v ∈ S_at t, y v) := by rw [← hcard_sum]
      _ = ∑ v ∈ S_at t, (1 - 2 * y v) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ v ∈ (B a).erase a, if L_of v ≤ t ∧ t < R_of v then (1 - 2 * y v) else 0 := by
        rw [hS_filter, Finset.sum_filter]
  -- Telescoping bound on the weighted sum of `g_at` over midpoints of `ivs`
  let C_target : ℝ := 2 * ∑ v ∈ Finset.univ \ B a, y v
  have hw_sum_le :
      (ivs.map (fun p => (p.2 - p.1) * g_at ((p.1 + p.2) / 2))).sum ≤
      (ivs.map (fun p => (p.2 - p.1) * C_target)).sum := by
    have hlhs_eq :
        (ivs.map (fun p => (p.2 - p.1) * g_at ((p.1 + p.2) / 2))).sum =
        ∑ v ∈ (B a).erase a, (1 - 2 * y v) *
          (ivs.map (fun p =>
            if L_of v ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < R_of v then p.2 - p.1 else 0)).sum := by
      have hmap_eq : ivs.map (fun p => (p.2 - p.1) * g_at ((p.1 + p.2) / 2)) =
          ivs.map (fun p => ∑ v ∈ (B a).erase a,
            (1 - 2 * y v) *
              (if L_of v ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < R_of v then p.2 - p.1 else 0)) := by
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨h1, h2⟩ := hiv_mid p hp
        rw [hg_eq _ h1 h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [hmap_eq, list_sum_finset_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      -- Factor `(1 - 2 * y v)` out of `(ivs.map ...).sum`
      clear hmap_eq
      induction ivs with
      | nil => simp
      | cons q tl ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
    rw [hlhs_eq]
    have hlhs_le :
        ∑ v ∈ (B a).erase a, (1 - 2 * y v) *
          (ivs.map (fun p =>
            if L_of v ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < R_of v then p.2 - p.1 else 0)).sum ≤
        ∑ v ∈ (B a).erase a, y v * (1 - 2 * y v) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hLv_mem : L_of v ∈ grid := (hgrid_mem _).mpr (by
        simp only [rawPts, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
        exact Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩)))
      have hRv_mem : R_of v ∈ grid := (hgrid_mem _).mpr (by
        simp only [rawPts, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
        exact Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩)))
      have hLR : L_of v ≤ R_of v := by
        have hlt : dist a v < 1 / 2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
        exact le_min (by linarith [hy_pos v]) (le_of_lt hlt)
      rw [sum_indicator_adjIntervals hgrid_pw hLv_mem hRv_mem hLR]
      have hdiff_le : R_of v - L_of v ≤ y v := by
        have : min (dist a v + y v) (1 / 2) ≤ dist a v + y v := min_le_left _ _
        dsimp [R_of, L_of]; linarith
      have hpos_12 : 0 ≤ 1 - 2 * y v := by linarith [hy_half v]
      calc
        (1 - 2 * y v) * (R_of v - L_of v) ≤ (1 - 2 * y v) * y v :=
          mul_le_mul_of_nonneg_left hdiff_le hpos_12
        _ = y v * (1 - 2 * y v) := mul_comm _ _
    have hrhs_eq :
        (ivs.map (fun p => (p.2 - p.1) * C_target)).sum =
        (1 - 2 * y a) * (∑ v ∈ Finset.univ \ B a, y v) := by
      have hfactor : ∀ s : List (ℝ × ℝ),
          (s.map (fun p => (p.2 - p.1) * C_target)).sum =
          (s.map (fun p => p.2 - p.1)).sum * C_target := by
        intro s; induction s with
        | nil => simp
        | cons q tl ih => simp [ih, add_mul]
      rw [hfactor ivs, hiv_total_len]
      dsimp [C_target]; ring
    linarith [ha_est]
  obtain ⟨p₀, hp₀_mem, hp₀_le⟩ := exists_le_of_weighted_list_sum_le hivs_ne
    (fun p hp => sub_pos.mpr (adjIntervals_pos hgrid_pw p hp)) hw_sum_le
  let t₀ : ℝ := (p₀.1 + p₀.2) / 2
  obtain ⟨ht₀_gt_raw, ht₀_lt_raw⟩ := hiv_mid p₀ hp₀_mem
  have ht₀_gt : y a < t₀ := ht₀_gt_raw
  have ht₀_lt : t₀ < 1 / 2 := ht₀_lt_raw
  let U : Finset V := Finset.univ.filter (fun v => dist a v + y v ≤ t₀)
  let S : Finset V := S_at t₀
  have ha_in_U : a ∈ U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    rw [dist_self a, zero_add]; exact le_of_lt ht₀_gt
  have hz_not_U : z_out ∉ U := by
    intro hzU
    have hle := (Finset.mem_filter.mp hzU).2
    have hge_half : 1 / 2 ≤ dist a z_out := by
      by_contra hlt
      exact hz_out (Finset.mem_filter.mpr ⟨Finset.mem_univ z_out, not_le.mp hlt⟩)
    linarith [hy_pos z_out]
  have hU_lt : U.card < Fintype.card V := by
    have hlt_u : U.card < (Finset.univ : Finset V).card :=
      Finset.card_lt_card ⟨Finset.subset_univ U, fun hsub => hz_not_U (hsub (Finset.mem_univ z_out))⟩
    simpa using hlt_u
  have hUS_disj : Disjoint U S := by
    rw [Finset.disjoint_left]
    intro v hvU hvS
    have h1 := (Finset.mem_filter.mp hvU).2
    have h2 := (Finset.mem_filter.mp hvS).2.2
    linarith
  have hU_out : ∀ u ∈ U, ∀ w : V, D.Adj u w → w ∈ U ∪ S := by
    intro u hu w huw
    have hu_le : dist a u + y u ≤ t₀ := (Finset.mem_filter.mp hu).2
    have hw_le : dist a w ≤ t₀ := (dist_triangle_step a u w huw).trans hu_le
    by_cases hw_full : dist a w + y w ≤ t₀
    · exact Finset.mem_union_left S (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_full⟩)
    · exact Finset.mem_union_right U
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_le, not_le.mp hw_full⟩)
  have hS_bound : (S.card : ℝ) ≤ 2 * ∑ v ∈ Finset.univ \ U, y v := by
    -- `S` and `Finset.univ \ (U ∪ S)` partition `Finset.univ \ U`, and `Finset.univ \ B a ⊆ Finset.univ \ (U ∪ S)`
    have hBa_sub : Finset.univ \ B a ⊆ Finset.univ \ (U ∪ S) := by
      intro v hv
      have hv_notB := (Finset.mem_sdiff.mp hv).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvUS => ?_⟩
      apply hv_notB
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      rcases Finset.mem_union.mp hvUS with hvU | hvS
      · have := (Finset.mem_filter.mp hvU).2
        linarith [hy_pos v]
      · have := (Finset.mem_filter.mp hvS).2.1
        linarith
    have hsum_rem : ∑ v ∈ Finset.univ \ B a, y v ≤ ∑ v ∈ Finset.univ \ (U ∪ S), y v :=
      Finset.sum_le_sum_of_subset_of_nonneg hBa_sub (fun v _ _ => hy_nn v)
    have hpart_compl : Finset.univ \ U = S ∪ (Finset.univ \ (U ∪ S)) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      have hnotU_of_S : v ∈ S → v ∉ U := fun hv => Finset.disjoint_right.mp hUS_disj hv
      tauto
    have hdisj_compl : Disjoint S (Finset.univ \ (U ∪ S)) := by
      rw [Finset.disjoint_left]
      intro v hvS hvRem
      exact (Finset.mem_sdiff.mp hvRem).2 (Finset.mem_union_right U hvS)
    have hsum_compl : ∑ v ∈ Finset.univ \ U, y v =
        (∑ v ∈ S, y v) + (∑ v ∈ Finset.univ \ (U ∪ S), y v) := by
      rw [hpart_compl, Finset.sum_union hdisj_compl]
    have hg0 : ((S.card : ℝ) - 2 * ∑ v ∈ S, y v) ≤ 2 * ∑ v ∈ Finset.univ \ B a, y v := hp₀_le
    linarith
  exact ⟨U, S, ⟨a, ha_in_U⟩, hU_lt, hUS_disj, hU_out, hS_bound⟩

/-! ### Fractional feedback vertex set lower bound and cycle-distribution duality -/

private theorem outDegree_induce_ge_sub_boundary {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (U S : Finset V)
    (hout : ∀ u ∈ U, ∀ w : V, D.Adj u w → w ∈ U ∪ S)
    (u : {v : V // v ∈ U}) :
    D.outDegree u.1 - S.card ≤ (D.induce (· ∈ U)).outDegree u := by
  have himg : ((D.induce (· ∈ U)).outNeighbors u).image Subtype.val =
      (D.outNeighbors u.1).filter (· ∈ U) := by
    ext w
    simp only [Finset.mem_image, Digraph.mem_outNeighbors, Digraph.induce, Finset.mem_filter]
    constructor
    · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩; exact ⟨hadj, hw'⟩
    · rintro ⟨hadj, hwU⟩; exact ⟨⟨w, hwU⟩, hadj, rfl⟩
  have hcard_eq : ((D.outNeighbors u.1).filter (· ∈ U)).card =
      (D.induce (· ∈ U)).outDegree u := by
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]; rfl
  have hsub : D.outNeighbors u.1 ⊆ (D.outNeighbors u.1).filter (· ∈ U) ∪ S := by
    intro w hw
    have hadj := D.mem_outNeighbors.mp hw
    rcases Finset.mem_union.mp (hout u.1 u.2 w hadj) with hwU | hwS
    · exact Finset.mem_union_left S (Finset.mem_filter.mpr ⟨hw, hwU⟩)
    · exact Finset.mem_union_right _ hwS
  have hle1 : D.outDegree u.1 ≤ ((D.outNeighbors u.1).filter (· ∈ U) ∪ S).card :=
    Finset.card_le_card hsub
  have hle2 : ((D.outNeighbors u.1).filter (· ∈ U) ∪ S).card ≤
      ((D.outNeighbors u.1).filter (· ∈ U)).card + S.card :=
    Finset.card_union_le _ _
  omega

private theorem sum_subtype_finset {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (y : V → ℝ) :
    (∑ u : {v : V // v ∈ U}, y u.1) = ∑ v ∈ U, y v := by
  have heq : U = (Finset.univ : Finset {v : V // v ∈ U}).image Subtype.val := by
    ext v; simp
  calc
    (∑ u : {v : V // v ∈ U}, y u.1)
        = ∑ v ∈ (Finset.univ : Finset {v : V // v ∈ U}).image Subtype.val, y v :=
      (Finset.sum_image (f := y) (fun _ _ _ _ h => Subtype.ext h)).symm
    _ = ∑ v ∈ U, y v := by rw [← heq]

private theorem fvs_induce_finset {V : Type*} [DecidableEq V]
    {D : Digraph V} {y : V → ℝ}
    (hy_fvs : ∀ c : List V, D.IsCycle c → (1 : ℝ) ≤ ∑ v ∈ c.toFinset, y v)
    (U : Finset V) :
    ∀ c' : List {v : V // v ∈ U}, (D.induce (· ∈ U)).IsCycle c' →
      (1 : ℝ) ≤ ∑ u ∈ c'.toFinset, y u.1 := by
  intro c' hc'
  have hc : D.IsCycle (c'.map Subtype.val) :=
    hc'.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h)
  have htf : (c'.map Subtype.val).toFinset = c'.toFinset.image Subtype.val := by
    ext v; simp
  have hsum : ∑ v ∈ (c'.map Subtype.val).toFinset, y v = ∑ u ∈ c'.toFinset, y u.1 := by
    rw [htf, Finset.sum_image (f := y) (fun _ _ _ _ h => Subtype.ext h)]
  rw [← hsum]
  exact hy_fvs _ hc

private theorem two_mul_sum_ge_of_fractionalFVS_pos :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n →
      ∀ (D : Digraph V) {δ : ℕ},
        (∀ v : V, δ ≤ D.outDegree v) →
        ∀ (y : V → ℝ),
          (∀ v : V, 0 < y v) →
          (∀ c : List V, D.IsCycle c → (1 : ℝ) ≤ ∑ v ∈ c.toFinset, y v) →
          (δ : ℝ) ≤ 2 * ∑ v : V, y v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hn D δ hdeg y hy_pos hy_fvs
    have hy_nn : ∀ v : V, 0 ≤ y v := fun v => le_of_lt (hy_pos v)
    rcases Nat.eq_zero_or_pos δ with rfl | hδ_pos
    · simp only [Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun v _ => hy_nn v))
    · have hcard2 : 2 ≤ Fintype.card V := by
        obtain ⟨v₀⟩ := ‹Nonempty V›
        have hsub : D.outNeighbors v₀ ⊆ Finset.univ.erase v₀ := fun w hw => by
          have hadj : D.Adj v₀ w := D.mem_outNeighbors.mp hw
          exact Finset.mem_erase.mpr
            ⟨fun heq => D.loopless v₀ (heq ▸ hadj), Finset.mem_univ w⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hle
        have hd0 := hdeg v₀
        dsimp [Digraph.outDegree] at hd0
        omega
      by_cases hex_big : ∃ v₀ : V, (1 / 2 : ℝ) ≤ y v₀
      · obtain ⟨v₀, hv₀⟩ := hex_big
        let U : Finset V := Finset.univ.erase v₀
        have hU_card : U.card = n - 1 := by
          simp [U, Finset.card_erase_of_mem, hn]
        have hU_pos : 0 < U.card := by omega
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hU_pos
        have : Nonempty {v : V // v ∈ U} := ⟨⟨u₀, hu₀⟩⟩
        have hW_card : Fintype.card {v : V // v ∈ U} = U.card := Fintype.card_coe U
        have hU_lt : U.card < n := by omega
        have hout_U : ∀ u ∈ U, ∀ w : V, D.Adj u w → w ∈ U ∪ ({v₀} : Finset V) := by
          intro u _ w _
          by_cases hw : w = v₀
          · subst hw; exact Finset.mem_union_right U (Finset.mem_singleton_self _)
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
        have hdeg' : ∀ u : {v : V // v ∈ U}, δ - 1 ≤ (D.induce (· ∈ U)).outDegree u := by
          intro u
          have hb := outDegree_induce_ge_sub_boundary D U {v₀} hout_U u
          simp only [Finset.card_singleton] at hb
          have := hdeg u.1
          omega
        have hih := ih U.card hU_lt hW_card (D.induce (· ∈ U)) hdeg'
          (fun u => y u.1) (fun u => hy_pos u.1) (fvs_induce_finset hy_fvs U)
        rw [sum_subtype_finset U y] at hih
        have hcast : ((δ - 1 : ℕ) : ℝ) = (δ : ℝ) - 1 := by
          rw [Nat.cast_sub hδ_pos, Nat.cast_one]
        rw [hcast] at hih
        have hsplit_sum : (∑ v : V, y v) = y v₀ + ∑ v ∈ U, y v := by
          dsimp [U]
          exact (Finset.add_sum_erase (Finset.univ : Finset V) y (Finset.mem_univ v₀)).symm
        rw [hsplit_sum]
        linarith
      · push Not at hex_big
        by_cases hstrong : ∀ a b : V, ∃ l : List V, D.IsWalk a b l
        · obtain ⟨U, S, hU_ne, hU_lt_card, _, hU_out, hS_bound⟩ :=
            exists_small_boundary_ball D hcard2 hstrong y hy_pos hex_big hy_fvs
          obtain ⟨u₀, hu₀⟩ := hU_ne
          have : Nonempty {v : V // v ∈ U} := ⟨⟨u₀, hu₀⟩⟩
          have hW_card : Fintype.card {v : V // v ∈ U} = U.card := Fintype.card_coe U
          have hU_lt : U.card < n := by rwa [hn] at hU_lt_card
          have hdeg' : ∀ u : {v : V // v ∈ U},
              δ - S.card ≤ (D.induce (· ∈ U)).outDegree u := by
            intro u
            have hb := outDegree_induce_ge_sub_boundary D U S hU_out u
            have := hdeg u.1
            omega
          have hih := ih U.card hU_lt hW_card (D.induce (· ∈ U)) hdeg'
            (fun u => y u.1) (fun u => hy_pos u.1) (fvs_induce_finset hy_fvs U)
          rw [sum_subtype_finset U y] at hih
          have hsub_cast : (δ : ℝ) - (S.card : ℝ) ≤ ((δ - S.card : ℕ) : ℝ) := by
            by_cases hle : S.card ≤ δ
            · rw [Nat.cast_sub hle]
            · have hzero : δ - S.card = 0 := by omega
              rw [hzero, Nat.cast_zero]
              have hlt : (δ : ℝ) < (S.card : ℝ) := by exact_mod_cast not_le.mp hle
              linarith
          have hpart : (∑ v ∈ U, y v) + (∑ v ∈ Finset.univ \ U, y v) = ∑ v : V, y v := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff (s := U) (t := Finset.univ)),
              Finset.union_sdiff_of_subset (Finset.subset_univ U)]
          linarith
        · push Not at hstrong
          obtain ⟨a₀, b₀, hno_walk⟩ := hstrong
          let U : Finset V := Finset.univ.filter (fun z => ∃ l : List V, D.IsWalk a₀ z l)
          have ha₀U : a₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, [], rfl⟩
          have hb₀_notU : b₀ ∉ U := fun hb => by
            obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hb).2
            exact hno_walk l hl
          have : Nonempty {v : V // v ∈ U} := ⟨⟨a₀, ha₀U⟩⟩
          have hW_card : Fintype.card {v : V // v ∈ U} = U.card := Fintype.card_coe U
          have hU_lt : U.card < n := by
            have : U.card < (Finset.univ : Finset V).card :=
              Finset.card_lt_card
                ⟨Finset.subset_univ U, fun hsub => hb₀_notU (hsub (Finset.mem_univ b₀))⟩
            simpa [hn] using this
          have hout_U : ∀ u ∈ U, ∀ w : V, D.Adj u w → w ∈ U ∪ (∅ : Finset V) := by
            intro u hu w huw
            obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hu).2
            exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ w, l ++ [w], hl.append ⟨huw, rfl⟩⟩)
          have hdeg' : ∀ u : {v : V // v ∈ U}, δ ≤ (D.induce (· ∈ U)).outDegree u := by
            intro u
            have hb := outDegree_induce_ge_sub_boundary D U ∅ hout_U u
            simp only [Finset.card_empty, Nat.sub_zero] at hb
            exact (hdeg u.1).trans hb
          have hih := ih U.card hU_lt hW_card (D.induce (· ∈ U)) hdeg'
            (fun u => y u.1) (fun u => hy_pos u.1) (fvs_induce_finset hy_fvs U)
          rw [sum_subtype_finset U y] at hih
          have hU_le : ∑ v ∈ U, y v ≤ ∑ v : V, y v :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun v _ _ => hy_nn v)
          linarith

/-- Bang-Jensen, Wang, and Wang Theorem 5.2 (`arXiv:2610.11517`): in every nonempty finite simple
loopless digraph `D` with minimum out-degree at least `δ`, every fractional feedback vertex set `y`
satisfies `δ ≤ 2 * ∑ v, y v`. -/
theorem two_mul_sum_ge_of_fractionalFVS {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {δ : ℕ} (hdeg : ∀ v : V, δ ≤ D.outDegree v)
    (y : V → ℝ) (hy_nn : ∀ v : V, 0 ≤ y v)
    (hy_fvs : ∀ c : List V, D.IsCycle c → (1 : ℝ) ≤ ∑ v ∈ c.toFinset, y v) :
    (δ : ℝ) ≤ 2 * ∑ v : V, y v := by
  let n := Fintype.card V
  let e := Fintype.equivFin V
  have hn_pos : 0 < n := Fintype.card_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let D' : Digraph (Fin n) := D.mapEquiv e
  let y' : Fin n → ℝ := fun i => y (e.symm i)
  have hdeg' : ∀ i : Fin n, δ ≤ D'.outDegree i := by
    intro i; rw [D.outDegree_mapEquiv e i]; exact hdeg (e.symm i)
  have hy'_fvs : ∀ c' : List (Fin n), D'.IsCycle c' → (1 : ℝ) ≤ ∑ i ∈ c'.toFinset, y' i := by
    intro c' hc'
    have hc : D.IsCycle (c'.map e.symm) :=
      hc'.map_injective e.symm e.symm.injective (fun a b h => by
        simpa [D', Digraph.mapEquiv] using h)
    have htf : (c'.map e.symm).toFinset = c'.toFinset.image e.symm := by ext v; simp
    have hsum : ∑ v ∈ (c'.map e.symm).toFinset, y v = ∑ i ∈ c'.toFinset, y' i := by
      rw [htf, Finset.sum_image (f := y) (fun _ _ _ _ h => e.symm.injective h)]
    rw [← hsum]
    exact hy_fvs _ hc
  have hsum_eq : (∑ i : Fin n, y' i) = ∑ v : V, y v :=
    Equiv.sum_comp e.symm y
  rw [← hsum_eq]
  by_contra hlt
  push Not at hlt
  let gap : ℝ := (δ : ℝ) - 2 * ∑ i : Fin n, y' i
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let ε : ℝ := gap / (4 * (n : ℝ))
  have hε_pos : 0 < ε := div_pos hgap_pos (by linarith)
  let y_eps : Fin n → ℝ := fun i => y' i + ε
  have hy_eps_pos : ∀ i : Fin n, 0 < y_eps i :=
    fun i => add_pos_of_nonneg_of_pos (hy_nn (e.symm i)) hε_pos
  have hy_eps_fvs : ∀ c' : List (Fin n), D'.IsCycle c' →
      (1 : ℝ) ≤ ∑ i ∈ c'.toFinset, y_eps i := by
    intro c' hc'
    refine (hy'_fvs c' hc').trans ?_
    exact Finset.sum_le_sum (fun i _ => by dsimp [y_eps]; linarith)
  have hge := two_mul_sum_ge_of_fractionalFVS_pos n (Fintype.card_fin n) D' hdeg'
    y_eps hy_eps_pos hy_eps_fvs
  have hsum_eps : (∑ i : Fin n, y_eps i) = (∑ i : Fin n, y' i) + (n : ℝ) * ε := by
    simp [y_eps, Finset.sum_add_distrib]
  have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn_real_pos
  have h2nε : 2 * ((n : ℝ) * ε) = gap / 2 := by
    dsimp [ε]; field_simp [hne_n]; ring
  rw [hsum_eps, mul_add, h2nε] at hge
  dsimp [gap] at hge
  linarith

/-- Minimax cycle-distribution duality via geometric Hahn–Banach separation: in every nonempty
finite simple loopless digraph `D` with minimum out-degree `δ ≥ 1`, there exists a probability
distribution `p` supported on vertex sets of directed cycles of `D` such that every vertex `v`
lies in a `p`-sampled cycle with probability at most `2 / δ`. -/
theorem exists_cycle_distribution_le_two_div {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {δ : ℕ} (hδ : 1 ≤ δ) (hdeg : ∀ v : V, δ ≤ D.outDegree v) :
    ∃ (cycles : Finset (Finset V)) (p : Finset V → ℝ),
      (∀ C ∈ cycles, ∃ c : List V, D.IsCycle c ∧ c.toFinset = C) ∧
      (∀ C ∈ cycles, 0 ≤ p C) ∧
      (∑ C ∈ cycles, p C = 1) ∧
      (∀ v : V, (∑ C ∈ cycles, if v ∈ C then p C else 0) ≤ 2 / (δ : ℝ)) := by
  let cycles : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter (fun C => ∃ c : List V, D.IsCycle c ∧ c.toFinset = C)
  have hδ_pos_real : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
  have h2δ_nn : (0 : ℝ) ≤ 2 / (δ : ℝ) := div_nonneg (by norm_num) (le_of_lt hδ_pos_real)
  let Δ : Set (Finset V → ℝ) :=
    { p | (∀ C ∈ cycles, 0 ≤ p C) ∧ (∀ C ∉ cycles, p C = 0) ∧ ∑ C ∈ cycles, p C = 1 }
  have hΔ_conv : Convex ℝ Δ := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    rcases hp₁ with ⟨h1_nn, h1_z, h1_s⟩
    rcases hp₂ with ⟨h2_nn, h2_z, h2_s⟩
    refine ⟨fun C hC => ?_, fun C hC => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (h1_nn C hC)) (mul_nonneg hb (h2_nn C hC))
    · simp [h1_z C hC, h2_z C hC]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h1_s, h2_s, mul_one, hab]
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed { p : Finset V → ℝ | ∀ C ∈ cycles, 0 ≤ p C } := by
      have : { p : Finset V → ℝ | ∀ C ∈ cycles, 0 ≤ p C } =
          ⋂ C : Finset V, ⋂ (_ : C ∈ cycles), { p : Finset V → ℝ | 0 ≤ p C } := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun C => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply C)
    have h2 : IsClosed { p : Finset V → ℝ | ∀ C ∉ cycles, p C = 0 } := by
      have : { p : Finset V → ℝ | ∀ C ∉ cycles, p C = 0 } =
          ⋂ C : Finset V, ⋂ (_ : C ∉ cycles), { p : Finset V → ℝ | p C = 0 } := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun C => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply C) continuous_const
    have h3 : IsClosed { p : Finset V → ℝ | ∑ C ∈ cycles, p C = 1 } :=
      isClosed_eq (continuous_finsetSum cycles (fun C _ => continuous_apply C)) continuous_const
    exact h1.inter (h2.inter h3)
  have hΔ_compact : IsCompact Δ := by
    have hbox : IsCompact (Set.pi Set.univ (fun (_ : Finset V) => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    refine hbox.of_isClosed_subset hΔ_closed ?_
    intro p ⟨hp_nn, hp_z, hp_s⟩ C _
    by_cases hC : C ∈ cycles
    · refine ⟨hp_nn C hC, ?_⟩
      have hle := Finset.single_le_sum (fun D hD => hp_nn D hD) hC
      linarith
    · rw [hp_z C hC]; exact ⟨le_refl 0, zero_le_one⟩
  let Φ : (Finset V → ℝ) → (V → ℝ) := fun p v =>
    ∑ C ∈ cycles, if v ∈ C then p C else 0
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun v =>
      continuous_finsetSum cycles fun C _ =>
        by by_cases hv : v ∈ C <;> simp [hv, continuous_apply, continuous_const]
  let K : Set (V → ℝ) := Φ '' Δ
  have hK_compact : IsCompact K := hΔ_compact.image hΦ_cont
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
    refine ⟨a • p₁ + b • p₂, hΔ_conv hp₁ hp₂ ha hb hab, ?_⟩
    ext v
    simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    split_ifs <;> ring
  let B_box : Set (V → ℝ) := { x : V → ℝ | ∀ v : V, x v ≤ 2 / (δ : ℝ) }
  have hB_conv : Convex ℝ B_box := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * x₁ v + b * x₂ v ≤ a * (2 / (δ : ℝ)) + b * (2 / (δ : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx₁ v) ha) (mul_le_mul_of_nonneg_left (hx₂ v) hb)
      _ = (a + b) * (2 / (δ : ℝ)) := by ring
      _ = 2 / (δ : ℝ) := by rw [hab, one_mul]
  have hB_closed : IsClosed B_box := by
    have : B_box = ⋂ v : V, { x : V → ℝ | x v ≤ 2 / (δ : ℝ) } := by ext x; simp [B_box]
    rw [this]
    exact isClosed_iInter fun v => isClosed_le (continuous_apply v) continuous_const
  by_cases hnot_disj : ¬ Disjoint K B_box
  · rw [Set.not_disjoint_iff] at hnot_disj
    obtain ⟨x, ⟨p, ⟨hp_nn, _, hp_s⟩, rfl⟩, hxB⟩ := hnot_disj
    exact ⟨cycles, p, fun C hC => (Finset.mem_filter.mp hC).2, hp_nn, hp_s, hxB⟩
  · push Not at hnot_disj
    obtain ⟨f, u, v_sep, hfu, huv, hvf⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_compact hB_conv hB_closed hnot_disj
    have h0_in_B : (0 : V → ℝ) ∈ B_box := fun _ => h2δ_nn
    have hv_neg : v_sep < 0 := by simpa using hvf 0 h0_in_B
    let u₀ : ℝ := -u
    have hu₀_pos : 0 < u₀ := by dsimp [u₀]; linarith
    let w : V → ℝ := fun z => - f (Pi.single z (1 : ℝ))
    have hw_nn : ∀ z : V, 0 ≤ w z := by
      intro z
      by_contra hneg
      push Not at hneg
      let M : ℝ := (|v_sep| + 1) / (- w z)
      have hM_nn : 0 ≤ M := div_nonneg (by positivity) (by linarith)
      let b_vec : V → ℝ := - (M • Pi.single z (1 : ℝ))
      have hb_in : b_vec ∈ B_box := by
        intro z'
        by_cases hzz : z' = z
        · subst hzz
          simp only [b_vec, Pi.neg_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          linarith
        · simp [b_vec, Pi.single_eq_of_ne hzz, h2δ_nn]
      have hfb := hvf b_vec hb_in
      have hfb_eq : f b_vec = M * w z := by
        simp only [b_vec, w, map_neg, map_smul, smul_eq_mul]
        ring
      have hMw : M * w z = - (|v_sep| + 1) := by
        have h1 : (- w z) * M = |v_sep| + 1 := mul_div_cancel₀ (|v_sep| + 1) (by linarith)
        linarith
      rw [hfb_eq, hMw] at hfb
      have habs : - |v_sep| ≤ v_sep := neg_abs_le v_sep
      linarith
    -- Upper bound on `(2 / δ) * ∑ z, w z` via the constant vector `(fun _ => 2 / δ) ∈ B_box`
    let b_const : V → ℝ := fun _ => 2 / (δ : ℝ)
    have hbc_in : b_const ∈ B_box := fun _ => le_refl _
    have hbc_decomp : b_const = ∑ z : V, (2 / (δ : ℝ)) • Pi.single z (1 : ℝ) := by
      ext z; simp [b_const, Pi.single_apply]
    have hbc_f : - f b_const = (2 / (δ : ℝ)) * ∑ z : V, w z := by
      rw [hbc_decomp, map_sum]
      simp only [map_smul, smul_eq_mul, w]
      rw [← Finset.mul_sum, Finset.sum_neg_distrib]
      ring
    have hsum_w_lt : (2 / (δ : ℝ)) * ∑ z : V, w z < u₀ := by
      have := hvf b_const hbc_in
      dsimp [u₀]; linarith
    -- Lower bound on every directed cycle via point masses in `Δ`
    have hw_cycle : ∀ c : List V, D.IsCycle c → u₀ < ∑ z ∈ c.toFinset, w z := by
      intro c hc
      let C := c.toFinset
      have hC_mem : C ∈ cycles := Finset.mem_filter.mpr ⟨Finset.mem_univ C, c, hc, rfl⟩
      let p_C : Finset V → ℝ := fun C' => if C' = C then 1 else 0
      have hpC_in : p_C ∈ Δ := by
        refine ⟨fun C' _ => by dsimp [p_C]; split_ifs <;> norm_num,
                fun C' hnot => by
                  dsimp [p_C]
                  split_ifs with heq
                  · exact False.elim (hnot (heq ▸ hC_mem))
                  · rfl, ?_⟩
        simp [p_C, hC_mem]
      have hΦ_pC : Φ p_C = ∑ z ∈ C, Pi.single z (1 : ℝ) := by
        ext z
        simp only [Φ, p_C, Finset.sum_apply, Pi.single_apply]
        have h1 : (∑ C' ∈ cycles, if z ∈ C' then (if C' = C then (1 : ℝ) else 0) else 0) =
            ∑ C' ∈ cycles, if C' = C then (if z ∈ C then (1 : ℝ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun C' _ => ?_
          by_cases h1 : C' = C
          · subst h1; split_ifs <;> rfl
          · simp [h1]
        rw [h1]
        simp [hC_mem]
      have hfK := hfu (Φ p_C) ⟨p_C, hpC_in, rfl⟩
      have hf_sum : - f (Φ p_C) = ∑ z ∈ C, w z := by
        rw [hΦ_pC, map_sum, ← Finset.sum_neg_distrib]
      dsimp [u₀]; linarith
    -- Rescale `y z := w z / u₀` to obtain a fractional feedback vertex set and derive contradiction
    let y : V → ℝ := fun z => w z / u₀
    have hy_nn : ∀ z : V, 0 ≤ y z := fun z => div_nonneg (hw_nn z) (le_of_lt hu₀_pos)
    have hy_fvs : ∀ c : List V, D.IsCycle c → (1 : ℝ) ≤ ∑ z ∈ c.toFinset, y z := by
      intro c hc
      have hlt := hw_cycle c hc
      have hdiv : (∑ z ∈ c.toFinset, y z) = (∑ z ∈ c.toFinset, w z) / u₀ := by
        simp only [y, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hdiv]
      exact (le_div_iff₀ hu₀_pos).mpr (by linarith)
    have hmain := two_mul_sum_ge_of_fractionalFVS D hdeg y hy_nn hy_fvs
    have hdiv_all : (∑ z : V, y z) = (∑ z : V, w z) / u₀ := by
      simp only [y, div_eq_mul_inv, ← Finset.sum_mul]
    rw [hdiv_all] at hmain
    have hu₀_le : u₀ ≤ (2 / (δ : ℝ)) * ∑ z : V, w z := by
      have h1 : (δ : ℝ) * u₀ ≤ 2 * ∑ z : V, w z := by
        have : (δ : ℝ) ≤ (2 * ∑ z : V, w z) / u₀ := by
          simpa [mul_div_assoc] using hmain
        exact (le_div_iff₀ hu₀_pos).mp this
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hδ_pos_real).mpr (by linarith)
    linarith

end TruthMines.Results.BermondThomassenDisjointCycles
