module

public import TruthMines.Results.CycleColoring.Positivity
public import TruthMines.Results.CycleColoring.MallowsSeries

/-!
# Cycle `k`-gap marginals and `KCycleLaws` for the Mallows cycle coloring

Combines the untranslated translation equation (`untranslate_eqn`), the cyclic trace
expansion (`cyc_expand_cyclicSeries_trans`), the `None^k` vanishing property
(`Chat_vanish_none_k`), and the single-block factorization (`Chat_single_block`) to show
that summing `cyc (p.cyclicSeries C)` over `k` consecutive unspecified sites on any cycle
of size `n ≥ 2` yields `Z_cyc(n) * mallowsColoring q p.t u`. Dividing by `Z_cyc(n) > 0`
produces a dihedral- and color-symmetric `k`-dependent proper `q`-coloring family across
all cycles satisfying `KCycleLaws k p (mallowsColoring q p.t)`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleColoring

open Series Tuning

section CycleExpandReplicate

private theorem cf_expand_none_mid {q : ℕ} (F : Series (Fin q))
    (v₁ v₂ : List (Option (Fin q))) :
    cf (expand F) (v₁ ++ none :: v₂) =
      ∑ i : Fin q, cf (expand F) (v₁ ++ some i :: v₂) := by
  induction v₁ generalizing F with
  | nil =>
    simp only [List.nil_append, expand, subst_cons, choices, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  | cons o v₁ ih =>
    simp only [List.cons_append, expand, subst_cons]
    change (∑ j ∈ choices true o, cf (expand (tail j F)) (v₁ ++ none :: v₂)) =
      ∑ i : Fin q, ∑ j ∈ choices true o, cf (expand (tail j F)) (v₁ ++ some i :: v₂)
    simp_rw [ih]
    exact Finset.sum_comm

private theorem cyc_expand_none_cons {q : ℕ} (F : Series (Fin q))
    (V : List (Option (Fin q))) :
    cyc (expand F) (none :: V) =
      ∑ i : Fin q, cyc (expand F) (some i :: V) := by
  unfold cyc
  simp only [List.length_cons]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rcases r with _ | r
  · simpa using cf_expand_none_mid F [] V
  · have hle : r ≤ V.length := by
      have := Finset.mem_range.mp hr
      omega
    rw [rot_succ_cons_eq none hle, cf_expand_none_mid]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rot_succ_cons_eq (some i) hle]

private theorem cyc_expand_map_some {q : ℕ} (F : Series (Fin q)) (u : List (Fin q)) :
    cyc (expand F) (u.map some) = cyc F u := by
  unfold cyc
  simp only [List.length_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [rot_map, expand, subst_map]

private theorem cyc_expand_replicate {q : ℕ} (F : Series (Fin q)) :
    ∀ (g : ℕ) (u : List (Fin q)),
      cyc (expand F) (List.replicate g none ++ u.map some) =
        ∑ a : Fin g → Fin q, cyc F (List.ofFn a ++ u)
  | 0, u => by
    rw [List.replicate_zero, List.nil_append, cyc_expand_map_some, Fintype.sum_unique]
    simp
  | g + 1, u => by
    rw [List.replicate_succ, List.cons_append, cyc_expand_none_cons]
    have hstep (i : Fin q) :
        cyc (expand F) (some i :: (List.replicate g none ++ u.map some)) =
          ∑ b : Fin g → Fin q, cyc F (i :: (List.ofFn b ++ u)) := by
      rw [cyc_rotate_one,
        show (List.replicate g (none : Option (Fin q)) ++ u.map some) ++ [some i] =
          List.replicate g none ++ (u ++ [i]).map some by simp [List.append_assoc],
        cyc_expand_replicate F g (u ++ [i])]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← List.append_assoc, ← cyc_rotate_one]
    simp_rw [hstep]
    let e : Fin q × (Fin g → Fin q) ≃ (Fin (g + 1) → Fin q) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => Fin.cons_self_tail f }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    simp [e]

end CycleExpandReplicate

section RotAndVanishK

private theorem rot_replicate_lt {α : Type} {k r : ℕ} (hr : r < k) (a : α) (v : List α) :
    rot r (List.replicate k a ++ v) =
      List.replicate (k - r) a ++ v ++ List.replicate r a := by
  have hk : k = r + (k - r) := by omega
  have hrep : List.replicate k a ++ v =
      List.replicate r a ++ (List.replicate (k - r) a ++ v) := by
    conv_lhs => rw [hk, List.replicate_add]
    rw [List.append_assoc]
  have hlen : (List.replicate r a).length = r := List.length_replicate
  calc rot r (List.replicate k a ++ v)
      = rot (List.replicate r a).length
          (List.replicate r a ++ (List.replicate (k - r) a ++ v)) := by rw [hlen, hrep]
    _ = (List.replicate (k - r) a ++ v) ++ List.replicate r a := rot_append_length _ _
    _ = List.replicate (k - r) a ++ v ++ List.replicate r a := by rw [List.append_assoc]

private theorem rot_replicate_add {q : ℕ} (k : ℕ) {u : List (Fin q)} {s : ℕ}
    (hs : s < u.length) :
    rot (k + s) (List.replicate k (none : Option (Fin q)) ++ u.map some) =
      (u.drop s).map some ++ List.replicate k none ++ (u.take s).map some := by
  have hu : u.map some = (u.take s).map some ++ (u.drop s).map some := by
    rw [← List.map_append, List.take_append_drop]
  have hlen : (List.replicate k (none : Option (Fin q)) ++ (u.take s).map some).length =
      k + s := by
    simp [Nat.min_eq_left hs.le]
  calc rot (k + s) (List.replicate k none ++ u.map some)
      = rot (List.replicate k (none : Option (Fin q)) ++ (u.take s).map some).length
          ((List.replicate k none ++ (u.take s).map some) ++ (u.drop s).map some) := by
            rw [hlen, List.append_assoc, ← hu]
    _ = (u.drop s).map some ++ (List.replicate k none ++ (u.take s).map some) :=
          rot_append_length _ _
    _ = (u.drop s).map some ++ List.replicate k none ++ (u.take s).map some := by
          rw [List.append_assoc]

private theorem cf_mul_letter_snoc {α : Type} [DecidableEq α] (f : Series α) (x b : α)
    (z : List α) :
    cf (f * letter x) (z ++ [b]) = if b = x then cf f z else 0 := by
  have hrev : (b :: z.reverse).reverse = z ++ [b] := by simp
  calc cf (f * letter x) (z ++ [b])
      = cf (rev (f * letter x)) (b :: z.reverse) := by rw [cf_rev, hrev]
    _ = cf (letter x * rev f) (b :: z.reverse) := by rw [rev_mul, rev_letter]
    _ = if b = x then cf (rev f) z.reverse else 0 := cf_letter_mul x b (rev f) z.reverse
    _ = if b = x then cf f z else 0 := by simp

private theorem elog_scale {α : Type} (ρ : ℝ) {u : Series α} (hu : cf u [] = 1) :
    elog (scale ρ u) = scale ρ (elog u) := by
  have heul : euler (scale ρ u) = scale ρ (euler u) := by
    ext w; simp [mul_left_comm]
  rw [elog, ← scale_inv ρ hu, heul, ← map_mul, elog]

private theorem cyc_scale {α : Type} (ρ : ℝ) (f : Series α) (w : List α) :
    cyc (scale ρ f) w = ρ ^ w.length * cyc f w := by
  unfold cyc
  simp only [cf_scale, length_rot, Finset.mul_sum]

private def VanishK {q : ℕ} (k : ℕ) (A : Series (Option (Fin q))) : Prop :=
  ∀ v₁ v₂ : List (Option (Fin q)), cf A (v₁ ++ List.replicate k none ++ v₂) = 0

private theorem VanishK.shift {q k : ℕ} (p : Tuning q) {A : Series (Option (Fin q))}
    (hA : VanishK k A) : VanishK k (p.shift A) := by
  intro v₁ v₂
  rw [cf_shift, hA v₁ v₂, mul_zero]

private theorem VanishK.D {q k : ℕ} (p : Tuning q) {A : Series (Option (Fin q))}
    (hA : VanishK k A) : VanishK k (p.D A) := by
  intro v₁ v₂
  rw [cf_D, hA v₁ v₂, mul_zero]

private theorem VanishK.euler {q k : ℕ} {A : Series (Option (Fin q))}
    (hA : VanishK k A) : VanishK k (Series.euler A) := by
  intro v₁ v₂
  rw [cf_euler, hA v₁ v₂, mul_zero]

private theorem VanishK.letter_some {q k : ℕ} (hk : 1 ≤ k) (i : Fin q) :
    VanishK k (letter (some i : Option (Fin q))) := by
  intro v₁ v₂
  rw [cf_letter]
  have hne : v₁ ++ List.replicate k (none : Option (Fin q)) ++ v₂ ≠ [some i] := by
    intro heq
    have hmem : (none : Option (Fin q)) ∈ v₁ ++ List.replicate k none ++ v₂ := by
      rw [List.mem_append, List.mem_append]
      exact Or.inl (Or.inr (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    rw [heq, List.mem_singleton] at hmem
    cases hmem
  simp only [hne, ↓reduceIte]

private theorem VanishK.letter_some_mul {q k : ℕ} (hk : 1 ≤ k) (i : Fin q)
    {A : Series (Option (Fin q))} (hA : VanishK k A) :
    VanishK k (letter (some i) * A) := by
  intro v₁ v₂
  rcases v₁ with _ | ⟨o, v₁⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [List.replicate_succ, cf_letter_mul]
  · simp only [List.cons_append, cf_letter_mul]
    split_ifs
    · exact hA v₁ v₂
    · rfl

private theorem VanishK.mul_of_none_zero {q k : ℕ} (_hk : 1 ≤ k)
    {X Y : Series (Option (Fin q))} (hX : VanishK k X) (hY : VanishK k Y)
    (hYnone : ∀ z, cf Y (none :: z) = 0) :
    VanishK k (X * Y) := by
  intro v₁ v₂
  set w := v₁ ++ List.replicate k (none : Option (Fin q)) ++ v₂
  rw [cf_mul]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm1 : m ≤ v₁.length
  · have hdrop : w.drop m = v₁.drop m ++ List.replicate k none ++ v₂ := by
      dsimp only [w]
      rw [List.append_assoc, List.drop_append_of_le_length hm1, List.append_assoc]
    rw [hdrop, hY, mul_zero]
  · by_cases hm2 : m < v₁.length + k
    · have hge1 : v₁.length ≤ m := by omega
      have hlt_rep : m - v₁.length < (List.replicate k (none : Option (Fin q))).length := by
        rw [List.length_replicate]; omega
      have hdrop : w.drop m =
          none :: (List.replicate (k - (m - v₁.length) - 1) none ++ v₂) := by
        dsimp only [w]
        rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hge1, List.nil_append,
          List.drop_append_of_le_length hlt_rep.le, List.drop_replicate]
        set rem := k - (m - v₁.length) - 1
        have hrem : k - (m - v₁.length) = rem + 1 := by omega
        rw [hrem, List.replicate_succ, List.cons_append]
      rw [hdrop, hYnone, mul_zero]
    · have hge2 : (v₁ ++ List.replicate k (none : Option (Fin q))).length ≤ m := by
        simp; omega
      have htake : w.take m =
          v₁ ++ List.replicate k none ++ v₂.take (m - (v₁.length + k)) := by
        dsimp only [w]
        rw [List.take_append, List.take_of_length_le hge2]
        simp
      rw [htake, hX, zero_mul]

private theorem inv_one_add_letter_some_eq {q : ℕ} (i : Fin q) (A : Series (Option (Fin q))) :
    (1 + letter (some i) * A)⁻¹ =
      1 - letter (some i) * (A * (1 + letter (some i) * A)⁻¹) := by
  have h0 : cf ((1 : Series (Option (Fin q))) + letter (some i) * A) [] = 1 := by simp
  have heq := mul_inv h0
  rw [add_mul, one_mul, mul_assoc] at heq
  exact eq_sub_iff_add_eq.mpr heq

private theorem cf_inv_one_add_letter_some_none {q : ℕ} (i : Fin q)
    (A : Series (Option (Fin q))) (z : List (Option (Fin q))) :
    cf (1 + letter (some i) * A)⁻¹ (none :: z) = 0 := by
  conv_lhs => rw [inv_one_add_letter_some_eq i A]
  simp [cf_letter_mul]

private theorem VanishK.inv_one_add_letter_some {q k : ℕ} (hk : 1 ≤ k) (i : Fin q)
    {A : Series (Option (Fin q))} (hA : VanishK k A) :
    VanishK k (1 + letter (some i) * A)⁻¹ := by
  set H := (1 + letter (some i) * A)⁻¹
  suffices hall : ∀ (n : ℕ) (v₁ v₂ : List (Option (Fin q))),
      v₁.length = n → cf H (v₁ ++ List.replicate k none ++ v₂) = 0 by
    intro v₁ v₂
    exact hall v₁.length v₁ v₂ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v₁ v₂ hlen
    have hw_ne : v₁ ++ List.replicate k (none : Option (Fin q)) ++ v₂ ≠ [] := by
      intro heq
      have : (v₁ ++ List.replicate k (none : Option (Fin q)) ++ v₂).length = 0 := by
        rw [heq]; rfl
      simp at this; omega
    conv_lhs => dsimp only [H]; rw [inv_one_add_letter_some_eq i A]
    change cf (1 - letter (some i) * (A * H)) (v₁ ++ List.replicate k none ++ v₂) = 0
    rw [cf_sub]
    have h1 : cf (1 : Series (Option (Fin q))) (v₁ ++ List.replicate k none ++ v₂) = 0 := by
      rw [cf_one]
      simp only [hw_ne, ↓reduceIte]
    rw [h1, zero_sub, neg_eq_zero]
    rcases v₁ with _ | ⟨o, v₁'⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [List.replicate_succ, cf_letter_mul]
    · simp only [List.cons_append, cf_letter_mul]
      split_ifs with ho
      · set w' := v₁' ++ List.replicate k (none : Option (Fin q)) ++ v₂
        change cf (A * H) w' = 0
        rw [cf_mul]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm1 : m ≤ v₁'.length
        · have hdrop : w'.drop m = v₁'.drop m ++ List.replicate k none ++ v₂ := by
            dsimp only [w']
            rw [List.append_assoc, List.drop_append_of_le_length hm1, List.append_assoc]
          have hlt : (v₁'.drop m).length < n := by
            rw [← hlen]; simp
          rw [hdrop, ih _ hlt (v₁'.drop m) v₂ rfl, mul_zero]
        · by_cases hm2 : m < v₁'.length + k
          · have hge1 : v₁'.length ≤ m := by omega
            have hlt_rep : m - v₁'.length < (List.replicate k (none : Option (Fin q))).length := by
              rw [List.length_replicate]; omega
            have hdrop : w'.drop m =
                none :: (List.replicate (k - (m - v₁'.length) - 1) none ++ v₂) := by
              dsimp only [w']
              rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hge1,
                List.nil_append, List.drop_append_of_le_length hlt_rep.le, List.drop_replicate]
              set rem := k - (m - v₁'.length) - 1
              have hrem : k - (m - v₁'.length) = rem + 1 := by omega
              rw [hrem, List.replicate_succ, List.cons_append]
            rw [hdrop, cf_inv_one_add_letter_some_none, mul_zero]
          · have hge2 : (v₁' ++ List.replicate k (none : Option (Fin q))).length ≤ m := by
              simp; omega
            have htake : w'.take m =
                v₁' ++ List.replicate k none ++ v₂.take (m - (v₁'.length + k)) := by
              dsimp only [w']
              rw [List.take_append, List.take_of_length_le hge2]
              simp
            rw [htake, hA, zero_mul]
      · rfl

private theorem cyc_elog_one_add_some_eq_zero {q k : ℕ} (hk : 1 ≤ k) (i : Fin q)
    {A : Series (Option (Fin q))} (hA : VanishK k A)
    {u : List (Fin q)} (_hu : u ≠ []) :
    cyc (elog (1 + letter (some i) * A)) (List.replicate k none ++ u.map some) = 0 := by
  set H := (1 + letter (some i) * A)⁻¹
  set Y := Series.euler (letter (some i) * A)
  have helog : elog (1 + letter (some i) * A) = H * Y := by
    simp [elog, H, Y]
  have hHY_vanish : VanishK k (H * Y) :=
    VanishK.mul_of_none_zero hk (VanishK.inv_one_add_letter_some hk i hA)
      (VanishK.euler (VanishK.letter_some_mul hk i hA))
      (fun z => by simp [Y, cf_letter_mul])
  have hHY_none (z : List (Option (Fin q))) : cf (H * Y) (none :: z) = 0 := by
    have ht : tail none H = 0 := by
      ext z'
      exact cf_inv_one_add_letter_some_none i A z'
    rw [cf_mul_cons, ht, zero_mul, cf_zero, add_zero]
    simp [Y, cf_letter_mul]
  rw [helog]
  unfold cyc
  have hlen : (List.replicate k (none : Option (Fin q)) ++ u.map some).length =
      k + u.length := by simp
  rw [hlen, Finset.sum_range_add]
  have hs1 : ∑ r ∈ Finset.range k,
      cf (H * Y) (rot r (List.replicate k none ++ u.map some)) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrl : r < k := Finset.mem_range.mp hr
    rw [rot_replicate_lt hrl]
    have hkr : k - r = (k - r - 1) + 1 := by omega
    rw [hkr, List.replicate_succ, List.cons_append, List.cons_append]
    exact hHY_none _
  have hs2 : ∑ s ∈ Finset.range u.length,
      cf (H * Y) (rot (k + s) (List.replicate k none ++ u.map some)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [rot_replicate_add k (Finset.mem_range.mp hs)]
    exact hHY_vanish _ _
  rw [hs1, hs2, add_zero]

end RotAndVanishK

section SingleBlockTheory

private def SingleBlock (q : ℕ) (t : ℝ) (A : Series (Option (Fin q))) : Prop :=
  ∃ αA : ℕ → ℕ → ℕ → ℝ,
    ∀ (a b : ℕ) (u : List (Fin q)), u ≠ [] →
      cf A (List.replicate a none ++ u.map some ++ List.replicate b none) =
        αA a u.length b * mallowsColoring q t u

private theorem SingleBlock.of_Chat {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    (p : Tuning q)
    (htune : (q : ℝ) * p.t * qInt k p.t = (1 + p.t) * qInt (k + 1) p.t)
    {C : Series (Fin q)} (hc : p.Solves letter C) :
    SingleBlock q p.t (Chat C) := by
  obtain ⟨αChat, hα⟩ := Chat_single_block hk hq p htune hc
  exact ⟨αChat, fun a b u _ => hα a b u⟩

private theorem SingleBlock.back {q : ℕ} (p : Tuning q) {A : Series (Option (Fin q))}
    (hA : SingleBlock q p.t A) : SingleBlock q p.t (p.back A) := by
  obtain ⟨αA, hα⟩ := hA
  refine ⟨fun a L b => p.t⁻¹ ^ (a + L + b + 1) * αA a L b, fun a b u hu => ?_⟩
  rw [cf_back, hα a b u hu]
  have hlen : (List.replicate a (none : Option (Fin q)) ++ u.map some ++
      List.replicate b none).length = a + u.length + b := by simp; omega
  rw [hlen, mul_assoc]

private theorem SingleBlock.shift {q : ℕ} (p : Tuning q) {A : Series (Option (Fin q))}
    (hA : SingleBlock q p.t A) : SingleBlock q p.t (p.shift A) := by
  obtain ⟨αA, hα⟩ := hA
  refine ⟨fun a L b => p.t ^ (a + L + b + 1) * αA a L b, fun a b u hu => ?_⟩
  rw [cf_shift, hα a b u hu]
  have hlen : (List.replicate a (none : Option (Fin q)) ++ u.map some ++
      List.replicate b none).length = a + u.length + b := by simp; omega
  rw [hlen, mul_assoc]

private theorem SingleBlock.D {q : ℕ} (p : Tuning q) {A : Series (Option (Fin q))}
    (hA : SingleBlock q p.t A) : SingleBlock q p.t (p.D A) := by
  obtain ⟨αA, hα⟩ := hA
  refine ⟨fun a L b => p.s⁻¹ * (1 - p.t ^ (a + L + b + 1)) * αA a L b, fun a b u hu => ?_⟩
  rw [cf_D, hα a b u hu]
  have hlen : (List.replicate a (none : Option (Fin q)) ++ u.map some ++
      List.replicate b none).length = a + u.length + b := by simp; omega
  rw [hlen]
  ring

private theorem SingleBlock.euler {q : ℕ} {t : ℝ} {A : Series (Option (Fin q))}
    (hA : SingleBlock q t A) : SingleBlock q t (Series.euler A) := by
  obtain ⟨αA, hα⟩ := hA
  refine ⟨fun a L b => ((a + L + b : ℕ) : ℝ) * αA a L b, fun a b u hu => ?_⟩
  rw [cf_euler, hα a b u hu]
  have hlen : (List.replicate a (none : Option (Fin q)) ++ u.map some ++
      List.replicate b none).length = a + u.length + b := by simp; omega
  rw [hlen, mul_assoc]

private theorem SingleBlock.letter_none_mul {q : ℕ} {t : ℝ} {A : Series (Option (Fin q))}
    (hA : SingleBlock q t A) : SingleBlock q t (letter none * A) := by
  obtain ⟨αA, hα⟩ := hA
  refine ⟨fun a L b => match a with | 0 => 0 | a' + 1 => αA a' L b, fun a b u hu => ?_⟩
  rcases a with _ | a'
  · rcases u with _ | ⟨c, u'⟩
    · exact absurd rfl hu
    · simp [cf_letter_mul]
  · simp only [List.replicate_succ, List.cons_append, cf_letter_mul, ↓reduceIte]
    exact hα a' b u hu

private theorem cf_mul_single_block {q : ℕ} {t : ℝ}
    (X Y : Series (Option (Fin q)))
    (αX αY : ℕ → ℕ → ℕ → ℝ) (a b : ℕ) {u : List (Fin q)} (hu : u ≠ [])
    (hY : ∀ a' ≤ a,
      cf Y (List.replicate a' none ++ u.map some ++ List.replicate b none) =
        αY a' u.length b * mallowsColoring q t u)
    (hX : ∀ c ≤ b,
      cf X (List.replicate a none ++ u.map some ++ List.replicate c none) =
        αX a u.length c * mallowsColoring q t u)
    (hmid : ∀ d : ℕ, 1 ≤ d → d < u.length →
      cf X (List.replicate a none ++ (u.take d).map some) = 0 ∨
        cf Y ((u.drop d).map some ++ List.replicate b none) = 0) :
    cf (X * Y) (List.replicate a none ++ u.map some ++ List.replicate b none) =
      ((∑ m ∈ Finset.range (a + 1),
          cf X (List.replicate m none) * αY (a - m) u.length b) +
       (∑ c ∈ Finset.range (b + 1),
          αX a u.length c * cf Y (List.replicate (b - c) none))) *
        mallowsColoring q t u := by
  set V := List.replicate a (none : Option (Fin q)) ++ u.map some ++ List.replicate b none
  have hu_pos : 1 ≤ u.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hu)
  have hV_len : V.length + 1 = (a + 1) + (u.length - 1) + (b + 1) := by
    simp [V]; omega
  rw [cf_mul, hV_len, Finset.sum_range_add, Finset.sum_range_add]
  have hs1 :
      ∑ m ∈ Finset.range (a + 1), cf X (V.take m) * cf Y (V.drop m) =
        (∑ m ∈ Finset.range (a + 1),
          cf X (List.replicate m none) * αY (a - m) u.length b) *
          mallowsColoring q t u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hle_rep : m ≤ (List.replicate a (none : Option (Fin q))).length := by
      rw [List.length_replicate]; exact hm_le
    have htake : V.take m = List.replicate m none := by
      dsimp only [V]
      rw [List.append_assoc, List.take_append_of_le_length hle_rep,
        List.take_replicate, Nat.min_eq_left hm_le]
    have hdrop : V.drop m =
        List.replicate (a - m) none ++ u.map some ++ List.replicate b none := by
      dsimp only [V]
      rw [List.append_assoc, List.drop_append_of_le_length hle_rep,
        List.drop_replicate, ← List.append_assoc]
    rw [htake, hdrop, hY (a - m) (by omega), mul_assoc]
  have hs2 :
      ∑ s ∈ Finset.range (u.length - 1),
        cf X (V.take ((a + 1) + s)) * cf Y (V.drop ((a + 1) + s)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hslt : s < u.length - 1 := Finset.mem_range.mp hs
    set d := s + 1
    have hd1 : 1 ≤ d := by omega
    have hd2 : d < u.length := by omega
    have had : (a + 1) + s = a + d := by omega
    rw [had]
    have hge_a : (List.replicate a (none : Option (Fin q))).length ≤ a + d := by simp
    have hle_au : a + d ≤ (List.replicate a (none : Option (Fin q)) ++ u.map some).length := by
      simp; omega
    have htake : V.take (a + d) = List.replicate a none ++ (u.take d).map some := by
      dsimp only [V]
      rw [List.take_append_of_le_length hle_au, List.take_append,
        List.take_of_length_le hge_a, List.length_replicate, Nat.add_sub_cancel_left,
        ← List.map_take]
    have hdrop : V.drop (a + d) = (u.drop d).map some ++ List.replicate b none := by
      dsimp only [V]
      rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hge_a,
        List.nil_append, List.length_replicate, Nat.add_sub_cancel_left,
        List.drop_append_of_le_length (by simp; omega), ← List.map_drop]
    rw [htake, hdrop]
    rcases hmid d hd1 hd2 with hX0 | hY0
    · rw [hX0, zero_mul]
    · rw [hY0, mul_zero]
  have hs3 :
      ∑ c ∈ Finset.range (b + 1),
        cf X (V.take ((a + 1) + (u.length - 1) + c)) *
          cf Y (V.drop ((a + 1) + (u.length - 1) + c)) =
      (∑ c ∈ Finset.range (b + 1),
        αX a u.length c * cf Y (List.replicate (b - c) none)) *
        mallowsColoring q t u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc_le : c ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
    have hidx : (a + 1) + (u.length - 1) + c = a + u.length + c := by omega
    rw [hidx]
    have hge_au :
        (List.replicate a (none : Option (Fin q)) ++ u.map some).length ≤
          a + u.length + c := by simp
    have hsub :
        a + u.length + c -
          (List.replicate a (none : Option (Fin q)) ++ u.map some).length = c := by simp
    have htake : V.take (a + u.length + c) =
        List.replicate a none ++ u.map some ++ List.replicate c none := by
      dsimp only [V]
      rw [List.take_append, List.take_of_length_le hge_au, hsub,
        List.take_replicate, Nat.min_eq_left hc_le]
    have hdrop : V.drop (a + u.length + c) = List.replicate (b - c) none := by
      dsimp only [V]
      rw [List.drop_append, List.drop_eq_nil_of_le hge_au, List.nil_append,
        hsub, List.drop_replicate]
    rw [htake, hdrop, hX c hc_le]
    ring
  rw [hs1, hs2, add_zero, hs3, ← add_mul]

private theorem inv_br_letter_none_eq {q : ℕ} (A : Series (Option (Fin q))) :
    (br (letter none) A)⁻¹ =
      1 + letter none * (A * (br (letter none) A)⁻¹) := by
  have h0 : cf (br (letter (none : Option (Fin q))) A) [] = 1 := br_nil' (letter_nil none) A
  have heq := mul_inv h0
  unfold br at heq
  rw [sub_mul, one_mul, mul_assoc] at heq
  exact eq_add_of_sub_eq heq

private theorem cf_inv_br_letter_none_some {q : ℕ} (A : Series (Option (Fin q)))
    (c : Fin q) (z : List (Option (Fin q))) :
    cf (br (letter none) A)⁻¹ (some c :: z) = 0 := by
  conv_lhs => rw [inv_br_letter_none_eq A]
  simp [cf_letter_mul]

private def βKAux {q : ℕ} (A K : Series (Option (Fin q)))
    (αA : ℕ → ℕ → ℕ → ℝ) (L b : ℕ) : ℕ → ℝ
  | 0 => 0
  | a' + 1 =>
      (∑ m : Fin (a' + 1),
        have : a' - m.val < a' + 1 := by omega
        cf A (List.replicate m.val none) * βKAux A K αA L b (a' - m.val)) +
      (∑ c ∈ Finset.range (b + 1),
        αA a' L c * cf K (List.replicate (b - c) none))
termination_by a => a

private theorem SingleBlock.inv_br_letter_none {q : ℕ} {t : ℝ}
    {A : Series (Option (Fin q))} (hA : SingleBlock q t A) :
    SingleBlock q t (br (letter none) A)⁻¹ := by
  obtain ⟨αA, hα⟩ := hA
  set K := (br (letter none) A)⁻¹
  refine ⟨fun a L b => βKAux A K αA L b a, fun a => ?_⟩
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b u hu
    rcases a with _ | a'
    · rcases u with _ | ⟨c, u'⟩
      · exact absurd rfl hu
      · simp only [List.replicate_zero, List.nil_append, List.map_cons, List.cons_append]
        rw [cf_inv_br_letter_none_some]
        unfold βKAux
        ring
    · simp only [List.replicate_succ, List.cons_append]
      conv_lhs => dsimp only [K]; rw [inv_br_letter_none_eq A]
      change cf (1 + letter none * (A * K))
        (none :: (List.replicate a' none ++ u.map some ++ List.replicate b none)) = _
      rw [cf_add]
      have h1 : cf (1 : Series (Option (Fin q)))
          (none :: (List.replicate a' none ++ u.map some ++ List.replicate b none)) = 0 := rfl
      rw [h1, zero_add, cf_letter_mul]
      simp only [↓reduceIte]
      have hmul := cf_mul_single_block (q := q) (t := t) A K αA
        (fun x L z => βKAux A K αA L z x) a' b hu
        (fun x hx => ih x (by omega) b u hu)
        (fun c _ => hα a' c u hu)
        (fun d _ hd2 => Or.inr (by
          have hne_drop : u.drop d ≠ [] := by
            intro he
            have : (u.drop d).length = 0 := by rw [he]; rfl
            simp at this; omega
          rcases hdrop_eq : u.drop d with _ | ⟨c, rest⟩
          · exact absurd hdrop_eq hne_drop
          · simp only [List.map_cons, List.cons_append]
            exact cf_inv_br_letter_none_some A c (rest.map some ++ List.replicate b none)))
      rw [hmul, ← Fin.sum_univ_eq_sum_range
        (fun m => cf A (List.replicate m none) * βKAux A K αA u.length b (a' - m))]
      conv_rhs => unfold βKAux

private theorem cyc_elog_br_single_block {q : ℕ} {t : ℝ} (k : ℕ)
    {A : Series (Option (Fin q))} (hA : SingleBlock q t A) :
    ∃ γ : ℕ → ℝ, ∀ u : List (Fin q), u ≠ [] →
      cyc (elog (br (letter none) A)) (List.replicate k none ++ u.map some) =
        γ u.length * mallowsColoring q t u := by
  set y : Series (Option (Fin q)) := letter none
  set K := (br y A)⁻¹
  set E := Series.euler (y * A)
  obtain ⟨αK, hK⟩ := SingleBlock.inv_br_letter_none hA
  obtain ⟨αE, hE⟩ := SingleBlock.euler (SingleBlock.letter_none_mul hA)
  have helog : elog (br y A) = - (K * E) := by
    have he_br : Series.euler (br y A) = - E := by
      unfold br E
      rw [map_sub, euler_one, zero_sub]
    rw [elog, he_br, mul_neg]
  have hKE_some (c : Fin q) (z : List (Option (Fin q))) :
      cf (K * E) (some c :: z) = 0 := by
    have ht : tail (some c) K = 0 := by
      ext z'
      exact cf_inv_br_letter_none_some A c z'
    rw [cf_mul_cons, ht, zero_mul, cf_zero, add_zero]
    simp [E, y, cf_letter_mul]
  refine ⟨fun L =>
    - ∑ r ∈ Finset.range k,
        ((∑ m ∈ Finset.range (k - r + 1),
            cf K (List.replicate m none) * αE (k - r - m) L r) +
         (∑ c ∈ Finset.range (r + 1),
            αK (k - r) L c * cf E (List.replicate (r - c) none))),
    fun u hu => ?_⟩
  rw [helog, cyc_neg]
  unfold cyc
  have hlen : (List.replicate k (none : Option (Fin q)) ++ u.map some).length =
      k + u.length := by simp
  rw [hlen, Finset.sum_range_add]
  have hs2 : ∑ s ∈ Finset.range u.length,
      cf (K * E) (rot (k + s) (List.replicate k none ++ u.map some)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hslt : s < u.length := Finset.mem_range.mp hs
    rw [rot_replicate_add k hslt]
    have hne_drop : u.drop s ≠ [] := by
      intro he
      have : (u.drop s).length = 0 := by rw [he]; rfl
      simp at this; omega
    rcases hdrop_eq : u.drop s with _ | ⟨c, rest⟩
    · exact absurd hdrop_eq hne_drop
    · simp [hKE_some]
  rw [hs2, add_zero, neg_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrl : r < k := Finset.mem_range.mp hr
  rw [rot_replicate_lt hrl]
  exact cf_mul_single_block K E αK αE (k - r) r hu
    (fun a' _ => hE a' r u hu)
    (fun c _ => hK (k - r) c u hu)
    (fun d _ hd2 => Or.inr (by
      have hne_drop : u.drop d ≠ [] := by
        intro he
        have : (u.drop d).length = 0 := by rw [he]; rfl
        simp at this; omega
      rcases hdrop_eq : u.drop d with _ | ⟨c, rest⟩
      · exact absurd hdrop_eq hne_drop
      · simp [E, y, cf_letter_mul]))

end SingleBlockTheory

section UntranslatedCycleTrace

private theorem cyc_elog_D_Chat {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    (p : Tuning q)
    (htune : (q : ℝ) * p.t * qInt k p.t = (1 + p.t) * qInt (k + 1) p.t)
    {C : Series (Fin q)} (hc : p.Solves letter C) :
    ∃ δ : ℕ → ℝ, ∀ u : List (Fin q), u ≠ [] →
      cyc (elog (p.D (Chat C))) (List.replicate k none ++ u.map some) =
        δ u.length * mallowsColoring q p.t u := by
  set C₀ := Chat C
  set S₀ := p.shift C₀
  set y : Series (Option (Fin q)) := letter none
  set K₀ := (br y S₀)⁻¹
  set U₀ := (p.D C₀)⁻¹
  set E₀ := Series.euler (p.D C₀)
  set c_corr : ℝ := p.s * ((q : ℝ) * p.a - (1 + p.t))
  have hy0 : cf y [] = 0 := letter_nil none
  have hyt : scale p.t y = p.t • y := scale_letter p.t none
  have hm : p.Letters (fun i : Fin q => letter (some i)) :=
    ⟨fun _ => letter_nil _, fun _ => scale_letter _ _⟩
  have huntr :
      (scale p.t (p.D C₀))⁻¹ - U₀ =
        (p.s * p.a) • ∑ i : Fin q, term (letter (some i)) S₀ +
          c_corr • (K₀ * y) :=
    p.untranslate_eqn hy0 hyt hm (p.solves_expand hc)
  have hD₀_nil : cf (p.D C₀) [] = 1 := p.D_nil (cf_Chat_nil hc.one)
  have hU₀_cf {w : List (Option (Fin q))} (hw : w ≠ []) :
      cf U₀ w =
        (p.t ^ w.length - 1)⁻¹ *
          ((p.s * p.a) * ∑ i : Fin q, cf (term (letter (some i)) S₀) w +
            c_corr * cf (K₀ * y) w) := by
    have hdiff := congrArg (fun f => cf f w) huntr
    rw [← scale_inv p.t hD₀_nil, cf_sub, cf_scale] at hdiff
    simp only [U₀, cf_add, cf_smul, cf_sum] at hdiff
    have hlhs : (p.t ^ w.length - 1) * cf U₀ w =
        p.t ^ w.length * cf (p.D C₀)⁻¹ w - cf (p.D C₀)⁻¹ w := by ring
    have hne : p.t ^ w.length - 1 ≠ 0 :=
      sub_ne_zero.mpr (p.pow_lt (List.length_pos_iff.mpr hw)).ne
    apply mul_left_cancel₀ hne
    rw [hlhs, hdiff, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hKy_comm : K₀ * y = y * (br S₀ y)⁻¹ := by
    calc K₀ * y
        = K₀ * (y * (br S₀ y * (br S₀ y)⁻¹)) := by rw [mul_inv (br_nil hy0 S₀), mul_one]
      _ = K₀ * ((y * br S₀ y) * (br S₀ y)⁻¹) := by rw [mul_assoc y]
      _ = K₀ * ((br y S₀ * y) * (br S₀ y)⁻¹) := by rw [br_comm]
      _ = (K₀ * br y S₀) * (y * (br S₀ y)⁻¹) := by simp only [mul_assoc]
      _ = y * (br S₀ y)⁻¹ := by rw [inv_mul (br_nil' hy0 S₀), one_mul]
  have hC₀_van : VanishK k C₀ := Chat_vanish_none_k hk hq p htune hc
  have hS₀_van : VanishK k S₀ := VanishK.shift p hC₀_van
  have hE₀_van : VanishK k E₀ := VanishK.euler (VanishK.D p hC₀_van)
  have hterm_van (i : Fin q) : VanishK k (term (letter (some i)) S₀) := by
    unfold term
    exact VanishK.mul_of_none_zero hk
      (VanishK.inv_one_add_letter_some hk i hS₀_van)
      (VanishK.letter_some hk i)
      (fun z => by simp [cf_letter])
  have hU_some_van (c : Fin q) (v₁ v₂ : List (Option (Fin q))) :
      cf U₀ ((some c :: v₁) ++ List.replicate k none ++ v₂) = 0 := by
    have hw : (some c :: v₁) ++ List.replicate k none ++ v₂ ≠ [] := by simp
    rw [hU₀_cf hw]
    have h1 : ∑ i : Fin q,
        cf (term (letter (some i)) S₀) ((some c :: v₁) ++ List.replicate k none ++ v₂) = 0 :=
      Finset.sum_eq_zero fun i _ => hterm_van i (some c :: v₁) v₂
    have h2 : cf (K₀ * y) ((some c :: v₁) ++ List.replicate k none ++ v₂) = 0 := by
      rw [hKy_comm]
      simp [y, cf_letter_mul]
    rw [h1, h2]
    ring
  have hU_some_none (c : Fin q) (z : List (Option (Fin q))) :
      cf U₀ ((some c :: z) ++ [none]) = 0 := by
    have hw : (some c :: z) ++ [none] ≠ [] := by simp
    rw [hU₀_cf hw]
    have h1 : ∑ i : Fin q, cf (term (letter (some i)) S₀) ((some c :: z) ++ [none]) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold term
      rw [cf_mul_letter_snoc]
      simp
    have h2 : cf (K₀ * y) ((some c :: z) ++ [none]) = 0 := by
      rw [hKy_comm]
      simp [y, cf_letter_mul]
    rw [h1, h2]
    ring
  have hU_none_some (z : List (Option (Fin q))) (c : Fin q) :
      cf U₀ ((none :: z) ++ [some c]) = 0 := by
    have hw : (none :: z) ++ [some c] ≠ [] := by simp
    rw [hU₀_cf hw]
    have h1 : ∑ i : Fin q, cf (term (letter (some i)) S₀) ((none :: z) ++ [some c]) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [term_alt (letter_nil (some i)) S₀]
      simp [cf_letter_mul]
    have h2 : cf (K₀ * y) ((none :: z) ++ [some c]) = 0 := by
      rw [cf_mul_letter_snoc]
      simp
    rw [h1, h2]
    ring
  have hC₀_sb : SingleBlock q p.t C₀ := SingleBlock.of_Chat hk hq p htune hc
  obtain ⟨αK₀, hK₀_sb⟩ := SingleBlock.inv_br_letter_none (SingleBlock.shift p hC₀_sb)
  obtain ⟨αE₀, hE₀_sb⟩ := SingleBlock.euler (SingleBlock.D p hC₀_sb)
  let αU : ℕ → ℕ → ℕ → ℝ := fun a L c =>
    match c with
    | 0 => 0
    | c' + 1 => (p.t ^ (a + L + (c' + 1)) - 1)⁻¹ * (c_corr * αK₀ a L c')
  have hU_sb : ∀ (a c : ℕ) (u : List (Fin q)), 1 ≤ a → u ≠ [] →
      cf U₀ (List.replicate a none ++ u.map some ++ List.replicate c none) =
        αU a u.length c * mallowsColoring q p.t u := by
    intro a c u ha hu
    have ha' : a = (a - 1) + 1 := by omega
    rcases c with _ | c'
    · simp only [List.replicate_zero, List.append_nil, αU, zero_mul]
      have hu_last : u = u.dropLast ++ [u.getLast hu] := (List.dropLast_append_getLast hu).symm
      conv_lhs => rw [ha', List.replicate_succ, hu_last]
      simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append]
      rw [← List.cons_append, ← List.append_assoc]
      exact hU_none_some (List.replicate (a - 1) none ++ u.dropLast.map some) (u.getLast hu)
    · set w := List.replicate a (none : Option (Fin q)) ++ u.map some ++
          List.replicate (c' + 1) none
      have hw : w ≠ [] := by simp [w]
      have hlen : w.length = a + u.length + (c' + 1) := by simp [w]; omega
      rw [hU₀_cf hw, hlen]
      have h1 : ∑ i : Fin q, cf (term (letter (some i)) S₀) w = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [term_alt (letter_nil (some i)) S₀]
        dsimp only [w]
        rw [ha', List.replicate_succ, List.cons_append, List.cons_append]
        simp [cf_letter_mul]
      have h2 : cf (K₀ * y) w = αK₀ a u.length c' * mallowsColoring q p.t u := by
        have hsnoc : w =
            (List.replicate a none ++ u.map some ++ List.replicate c' none) ++ [none] := by
          dsimp only [w]
          rw [List.replicate_succ', ← List.append_assoc]
        rw [hsnoc, cf_mul_letter_snoc]
        simp only [↓reduceIte]
        exact hK₀_sb a c' u hu
      rw [h1, h2]
      dsimp only [αU]
      ring
  refine ⟨fun L =>
    ∑ r ∈ Finset.range k,
      ((∑ m ∈ Finset.range (k - r + 1),
          cf U₀ (List.replicate m none) * αE₀ (k - r - m) L r) +
       (∑ c ∈ Finset.range (r + 1),
          αU (k - r) L c * cf E₀ (List.replicate (r - c) none))),
    fun u hu => ?_⟩
  change cyc (U₀ * E₀) (List.replicate k none ++ u.map some) = _
  unfold cyc
  have hlen : (List.replicate k (none : Option (Fin q)) ++ u.map some).length =
      k + u.length := by simp
  rw [hlen, Finset.sum_range_add]
  have hs2 : ∑ s ∈ Finset.range u.length,
      cf (U₀ * E₀) (rot (k + s) (List.replicate k none ++ u.map some)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hslt : s < u.length := Finset.mem_range.mp hs
    rw [rot_replicate_add k hslt]
    have hne_drop : u.drop s ≠ [] := by
      intro he
      have : (u.drop s).length = 0 := by rw [he]; rfl
      simp at this; omega
    rcases hdrop_eq : u.drop s with _ | ⟨c, rest⟩
    · exact absurd hdrop_eq hne_drop
    · set v₁ := rest.map some
      set v₂ := (u.take s).map some
      change cf (U₀ * E₀) ((some c :: v₁) ++ List.replicate k none ++ v₂) = 0
      set V := (some c :: v₁) ++ List.replicate k none ++ v₂
      rw [cf_mul]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm1 : m ≤ (some c :: v₁).length
      · have hdrop : V.drop m = (some c :: v₁).drop m ++ List.replicate k none ++ v₂ := by
          dsimp only [V]
          rw [List.append_assoc, List.drop_append_of_le_length hm1, List.append_assoc]
        rw [hdrop, hE₀_van, mul_zero]
      · by_cases hm2 : m < (some c :: v₁).length + k
        · set d := m - (some c :: v₁).length
          have hd1 : 1 ≤ d := by omega
          have hd2 : d ≤ k := by omega
          have hge1 : (some c :: v₁).length ≤ m := by omega
          have hle2 : m ≤ ((some c :: v₁) ++ List.replicate k (none : Option (Fin q))).length := by
            rw [List.length_append, List.length_replicate]; omega
          set d' := d - 1
          have hd' : d = d' + 1 := by omega
          have htake : V.take m =
              (some c :: (v₁ ++ List.replicate d' none)) ++ [none] := by
            dsimp only [V]
            rw [List.take_append_of_le_length hle2, List.take_append,
              List.take_of_length_le hge1,
              show m - (some c :: v₁).length = d from rfl,
              List.take_replicate, Nat.min_eq_left hd2,
              hd', List.replicate_succ',
              List.cons_append, ← List.append_assoc, List.cons_append]
          rw [htake, hU_some_none, zero_mul]
        · have hge2 :
            ((some c :: v₁) ++ List.replicate k (none : Option (Fin q))).length ≤ m := by
            rw [List.length_append, List.length_replicate]; omega
          have hsub2 :
              m - ((some c :: v₁) ++ List.replicate k (none : Option (Fin q))).length =
                m - ((some c :: v₁).length + k) := by
            rw [List.length_append, List.length_replicate]
          have htake : V.take m =
              (some c :: v₁) ++ List.replicate k none ++
                v₂.take (m - ((some c :: v₁).length + k)) := by
            dsimp only [V]
            rw [List.take_append, List.take_of_length_le hge2, hsub2]
          rw [htake, hU_some_van, zero_mul]
  rw [hs2, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrl : r < k := Finset.mem_range.mp hr
  have hkr_pos : 1 ≤ k - r := by omega
  rw [rot_replicate_lt hrl]
  exact cf_mul_single_block U₀ E₀ αU αE₀ (k - r) r hu
    (fun a' _ => hE₀_sb a' r u hu)
    (fun c _ => hU_sb (k - r) c u hkr_pos hu)
    (fun d hd1 hd2 => Or.inl (by
      have hkr' : k - r = (k - r - 1) + 1 := by omega
      have htu : u.take d ≠ [] := by
        intro he
        have : (u.take d).length = 0 := by rw [he]; rfl
        simp [Nat.min_eq_left hd2.le] at this; omega
      have htu_last : u.take d = (u.take d).dropLast ++ [(u.take d).getLast htu] :=
        (List.dropLast_append_getLast htu).symm
      rw [hkr', List.replicate_succ, htu_last]
      simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append]
      rw [← List.cons_append, ← List.append_assoc]
      exact hU_none_some
        (List.replicate (k - r - 1) none ++ (u.take d).dropLast.map some)
        ((u.take d).getLast htu)))

theorem sum_k_cyc_cyclicSeries_proportional {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    (p : Tuning q)
    (htune : (q : ℝ) * p.t * qInt k p.t = (1 + p.t) * qInt (k + 1) p.t)
    {C : Series (Fin q)} (hc : p.Solves letter C) :
    ∃ μ : ℕ → ℝ, ∀ u : List (Fin q), u ≠ [] →
      (∑ a : Fin k → Fin q, cyc (p.cyclicSeries C) (List.ofFn a ++ u)) =
        μ u.length * mallowsColoring q p.t u := by
  set C₀ := Chat C
  have hC₀_sb : SingleBlock q p.t C₀ := SingleBlock.of_Chat hk hq p htune hc
  have hC₀_van : VanishK k C₀ := Chat_vanish_none_k hk hq p htune hc
  obtain ⟨δ, hδ⟩ := cyc_elog_D_Chat hk hq p htune hc
  obtain ⟨γ_b, hγ_b⟩ := cyc_elog_br_single_block k (SingleBlock.back p hC₀_sb)
  obtain ⟨γ_0, hγ_0⟩ := cyc_elog_br_single_block k hC₀_sb
  obtain ⟨γ_1, hγ_1⟩ := cyc_elog_br_single_block k (SingleBlock.shift p hC₀_sb)
  obtain ⟨γ_2, hγ_2⟩ := cyc_elog_br_single_block k (SingleBlock.shift p (SingleBlock.shift p hC₀_sb))
  have hD₀_nil : cf (p.D C₀) [] = 1 := p.D_nil (cf_Chat_nil hc.one)
  refine ⟨fun L =>
    (p.t⁻¹ ^ (k + L) - p.t ^ (k + L)) * δ L +
      (- γ_b L + ((q : ℝ) - 1) * γ_0 L - ((q : ℝ) - 1) * γ_1 L + γ_2 L),
    fun u hu => ?_⟩
  rw [← cyc_expand_replicate (p.cyclicSeries C) k u]
  set W := List.replicate k (none : Option (Fin q)) ++ u.map some
  have hW_len : W.length = k + u.length := by simp [W]
  rw [p.cyc_expand_cyclicSeries_trans hc.one (cf_Chat_nil hc.one) (expand_eq_trans_Chat C) W]
  have hsum0 :
      ∑ i : Fin q,
        (cyc (elog (1 + letter (some i) * C₀)) W -
         cyc (elog (1 + letter (some i) * p.shift C₀)) W) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [cyc_elog_one_add_some_eq_zero hk i hC₀_van hu,
      cyc_elog_one_add_some_eq_zero hk i (VanishK.shift p hC₀_van) hu, sub_self]
  rw [hsum0, sub_zero, elog_scale p.t⁻¹ hD₀_nil, elog_scale p.t hD₀_nil,
    cyc_scale, cyc_scale, hW_len, hδ u hu, hγ_b u hu, hγ_0 u hu, hγ_1 u hu, hγ_2 u hu]
  ring

theorem sum_k_cyc_cyclicSeries_eq {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    (p : Tuning q)
    (htune : (q : ℝ) * p.t * qInt k p.t = (1 + p.t) * qInt (k + 1) p.t)
    {C : Series (Fin q)} (hc : p.Solves letter C)
    {u : List (Fin q)} (hu : u ≠ []) :
    (∑ a : Fin k → Fin q, cyc (p.cyclicSeries C) (List.ofFn a ++ u)) =
      (∑ w : Fin (k + u.length) → Fin q, cyc (p.cyclicSeries C) (List.ofFn w)) *
        mallowsColoring q p.t u := by
  obtain ⟨μ, hμ⟩ := sum_k_cyc_cyclicSeries_proportional hk hq p htune hc
  set m := u.length
  have hm_pos : 0 < m := List.length_pos_iff.mpr hu
  have hsum_all :
      (∑ f : Fin m → Fin q, ∑ a : Fin k → Fin q,
        cyc (p.cyclicSeries C) (List.ofFn a ++ List.ofFn f)) =
      ∑ w : Fin (k + m) → Fin q, cyc (p.cyclicSeries C) (List.ofFn w) := by
    rw [Finset.sum_comm]
    let e : (Fin k → Fin q) × (Fin m → Fin q) ≃ (Fin (k + m) → Fin q) :=
      { toFun := fun ab i =>
          if h : i.val < k then ab.1 ⟨i.val, h⟩ else ab.2 ⟨i.val - k, by omega⟩
        invFun := fun w =>
          (fun i => w ⟨i.val, by omega⟩, fun j => w ⟨k + j.val, by omega⟩)
        left_inv := fun ab => by
          ext i
          · simp [i.isLt]
          · have hnot : ¬ (k + i.val < k) := by omega
            simp [hnot]
        right_inv := fun w => by
          funext i
          dsimp
          by_cases h : i.val < k
          · simp [h]
          · simp only [h, ↓reduceDIte]
            exact congrArg w (Fin.ext (by simp only; omega)) }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => ?_
    congr 1
    apply List.ext_getElem (by simp)
    intro idx h1 h2
    simp only [List.getElem_ofFn]
    dsimp only [e]
    by_cases hlt : idx < k
    · have hlt' : idx < (List.ofFn a).length := by simpa using hlt
      rw [List.getElem_append_left hlt']
      simp [hlt]
    · have hge' : (List.ofFn a).length ≤ idx := by simp; omega
      rw [List.getElem_append_right hge']
      simp [hlt]
  have hμ_eval :
      μ m = ∑ w : Fin (k + m) → Fin q, cyc (p.cyclicSeries C) (List.ofFn w) := by
    have hlhs :
        (∑ f : Fin m → Fin q, ∑ a : Fin k → Fin q,
          cyc (p.cyclicSeries C) (List.ofFn a ++ List.ofFn f)) = μ m := by
      have hcongr :
          (∑ f : Fin m → Fin q, ∑ a : Fin k → Fin q,
            cyc (p.cyclicSeries C) (List.ofFn a ++ List.ofFn f)) =
          ∑ f : Fin m → Fin q, μ m * mallowsColoring q p.t (List.ofFn f) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        have hf_ne : List.ofFn f ≠ [] := by
          intro he
          have : (List.ofFn f).length = 0 := by rw [he]; rfl
          simp at this; omega
        simpa [m] using hμ (List.ofFn f) hf_ne
      rw [hcongr, ← Finset.mul_sum, sum_mallowsColoring_all hq p.pos p.lt m, mul_one]
    rw [← hlhs, hsum_all]
  rw [hμ u hu, hμ_eval]

end UntranslatedCycleTrace

section KMarginalLaws

private theorem sumGap_eq_sum_ofFn {α : Type} [Fintype α] (f : List α → ℝ) :
    ∀ (g : ℕ) (u v : List α),
      sumGap f g u v = ∑ a : Fin g → α, f (u ++ List.ofFn a ++ v)
  | 0, u, v => by
    rw [sumGap, Fintype.sum_unique]
    simp
  | g + 1, u, v => by
    rw [sumGap]
    simp_rw [sumGap_eq_sum_ofFn f g]
    let e : α × (Fin g → α) ≃ (Fin (g + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun h => (h 0, Fin.tail h)
        left_inv := fun p => by ext <;> simp
        right_inv := fun h => Fin.cons_self_tail h }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    simp [e, List.append_assoc]

private theorem kmarginal_interval {α : Type} [Fintype α] {k : ℕ} {c : List α → ℝ}
    (gap : ∀ {g : ℕ}, k ≤ g → ∀ u v, sumGap c g u v = c u * c v)
    (u : List α) :
    ∀ (ws : List (ℕ × List α)), (∀ b ∈ ws, k ≤ b.1) →
      kmarginal c u ws = c u * (ws.map fun b => c b.2).prod
  | [], _ => by simp [kmarginal]
  | (g, w) :: ws, hgap => by
    have hg : k ≤ g := hgap (g, w) (by simp)
    have hws : ∀ b ∈ ws, k ≤ b.1 := fun b hb => hgap b (List.mem_cons_of_mem _ hb)
    rw [kmarginal, sumGap_eq_sum_ofFn]
    have hstep (a : Fin g → α) :
        kmarginal c (u ++ List.ofFn a ++ w) ws =
          c (u ++ List.ofFn a ++ w) * (ws.map fun b => c b.2).prod :=
      kmarginal_interval gap (u ++ List.ofFn a ++ w) ws hws
    simp_rw [hstep, ← Finset.sum_mul, ← sumGap_eq_sum_ofFn, gap hg u w]
    simp [mul_assoc]

private theorem kmarginal_cycle {α : Type} [Fintype α] {k : ℕ} {p c : List α → ℝ}
    (_hc_nil : c [] = 1)
    (gap : ∀ {g : ℕ}, k ≤ g → ∀ u v, sumGap c g u v = c u * c v)
    (hole : ∀ {g : ℕ}, k ≤ g → ∀ v : List α, 2 ≤ g + v.length → sumGap p g [] v = c v)
    (blocks : List (ℕ × List α))
    (hgap : ∀ b ∈ blocks, k ≤ b.1)
    (hlen : 2 ≤ cycleLength blocks) :
    kmarginal p [] blocks = (blocks.map fun b => c b.2).prod := by
  cases blocks with
  | nil => simp [cycleLength] at hlen
  | cons b₀ ws =>
    rcases b₀ with ⟨g₁, w₁⟩
    have hg₁ : k ≤ g₁ := hgap (g₁, w₁) (by simp)
    have hws : ∀ b ∈ ws, k ≤ b.1 := fun b hb => hgap b (List.mem_cons_of_mem _ hb)
    suffices hcomm :
        ∀ (ws' : List (ℕ × List α)) (v : List α),
          2 ≤ g₁ + v.length + cycleLength ws' →
          sumGap (fun pref => kmarginal p pref ws') g₁ [] v = kmarginal c v ws' by
      rw [kmarginal, hcomm ws w₁ (by simpa [cycleLength] using hlen),
        kmarginal_interval gap w₁ ws hws, List.map_cons, List.prod_cons]
    clear hgap hws hlen w₁
    intro ws'
    induction ws' with
    | nil =>
      intro v hv
      simp only [kmarginal]
      exact hole hg₁ v (by simpa [cycleLength] using hv)
    | cons b₂ ws'' ih =>
      rcases b₂ with ⟨g₂, w₂⟩
      intro v hv
      simp only [kmarginal, sumGap_eq_sum_ofFn, List.nil_append]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      have hassoc (a₁ : Fin g₁ → α) :
          (List.ofFn a₁ ++ v) ++ List.ofFn a₂ ++ w₂ =
            [] ++ List.ofFn a₁ ++ (v ++ List.ofFn a₂ ++ w₂) := by
        rw [List.nil_append, List.append_assoc, List.append_assoc, List.append_assoc]
      simp_rw [hassoc]
      rw [← sumGap_eq_sum_ofFn (fun pref => kmarginal p pref ws'') g₁ [] (v ++ List.ofFn a₂ ++ w₂)]
      refine ih (v ++ List.ofFn a₂ ++ w₂) ?_
      dsimp only [cycleLength] at hv ⊢
      rw [List.length_append, List.length_append, List.length_ofFn]
      omega

private theorem sumGap_mallowsColoring {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (htune : (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t)
    {g : ℕ} (hg : k ≤ g) :
    ∀ u v : List (Fin q),
      sumGap (mallowsColoring q t) g u v =
        mallowsColoring q t u * mallowsColoring q t v := by
  induction g, hg using Nat.le_induction with
  | base =>
    intro u v
    rw [sumGap_eq_sum_ofFn]
    exact sum_mallowsColoring_k_gap hk hq ht0 ht1 htune u v
  | succ g _ ih =>
    intro u v
    rw [sumGap]
    simp_rw [ih _ v, ← Finset.sum_mul, sum_mallowsColoring_snoc hq ht0 ht1 u]

theorem mallows_k_cycle_laws {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    (p : Tuning q)
    (htune : (q : ℝ) * p.t * qInt k p.t = (1 + p.t) * qInt (k + 1) p.t)
    {C : Series (Fin q)} (hc : p.Solves letter C) :
    ∃ p_law : List (Fin q) → ℝ, KCycleLaws k p_law (mallowsColoring q p.t) := by
  let Z_cyc : ℕ → ℝ := fun n =>
    ∑ f : Fin n → Fin q, cyc (p.cyclicSeries C) (List.ofFn f)
  have hZ_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Z_cyc n :=
    p.sum_cyc_cyclicSeries_pos hc hq hn
  let p_law : List (Fin q) → ℝ := fun w =>
    if 2 ≤ w.length then cyc (p.cyclicSeries C) w / Z_cyc w.length else 0
  have hrot (i : Fin q) (w : List (Fin q)) : p_law (i :: w) = p_law (w ++ [i]) := by
    have hlen : (w ++ [i]).length = w.length + 1 := by simp
    simp only [p_law, List.length_cons, hlen, cyc_rotate_one]
  have htotal (n : ℕ) (hn : 2 ≤ n) : (∑ w : Fin n → Fin q, p_law (List.ofFn w)) = 1 := by
    have hcongr :
        (∑ w : Fin n → Fin q, p_law (List.ofFn w)) =
          (∑ w : Fin n → Fin q, cyc (p.cyclicSeries C) (List.ofFn w)) / Z_cyc n := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [p_law, hn, div_eq_mul_inv]
    rw [hcongr]
    exact div_self (hZ_pos hn).ne'
  have hhole_ne :
      ∀ {g : ℕ}, k ≤ g → ∀ v : List (Fin q), v ≠ [] →
        sumGap p_law g [] v = mallowsColoring q p.t v := by
    intro g hg
    induction g, hg using Nat.le_induction with
    | base =>
      intro v hv
      have hv_pos : 1 ≤ v.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hv)
      have hlen2 : 2 ≤ k + v.length := by omega
      rw [sumGap_eq_sum_ofFn]
      have hcongr :
          (∑ a : Fin k → Fin q, p_law ([] ++ List.ofFn a ++ v)) =
            (∑ a : Fin k → Fin q, cyc (p.cyclicSeries C) (List.ofFn a ++ v)) /
              Z_cyc (k + v.length) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hlen_a : (List.ofFn a ++ v).length = k + v.length := by simp
        simp only [List.nil_append, p_law, hlen_a, hlen2, ↓reduceIte, div_eq_mul_inv]
      rw [hcongr, sum_k_cyc_cyclicSeries_eq hk hq p htune hc hv]
      exact mul_div_cancel_left₀ _ (hZ_pos hlen2).ne'
    | succ g _ ih =>
      intro v hv
      rw [sumGap]
      have hrot_gap (i : Fin q) :
          sumGap p_law g ([] ++ [i]) v = sumGap p_law g [] (v ++ [i]) := by
        rw [sumGap_eq_sum_ofFn, sumGap_eq_sum_ofFn]
        refine Finset.sum_congr rfl fun a _ => ?_
        simpa [List.append_assoc] using hrot i (List.ofFn a ++ v)
      simp_rw [hrot_gap]
      have hstep (i : Fin q) :
          sumGap p_law g [] (v ++ [i]) = mallowsColoring q p.t (v ++ [i]) :=
        ih (v ++ [i]) (by simp)
      simp_rw [hstep]
      exact sum_mallowsColoring_snoc hq p.pos p.lt v
  have hhole :
      ∀ {g : ℕ}, k ≤ g → ∀ v : List (Fin q), 2 ≤ g + v.length →
        sumGap p_law g [] v = mallowsColoring q p.t v := by
    intro g hg v hlen
    rcases eq_or_ne v [] with rfl | hv
    · have hg2 : 2 ≤ g := by simpa using hlen
      rw [sumGap_eq_sum_ofFn]
      simp only [List.nil_append, List.append_nil, mallowsColoring_nil]
      exact htotal g hg2
    · exact hhole_ne hg v hv
  refine ⟨p_law,
    { empty := mallowsColoring_nil q p.t
      nonneg := fun w => by
        dsimp only [p_law]
        split_ifs with hw
        · exact div_nonneg (p.cyc_cyclicSeries_nonneg hc w) (hZ_pos hw).le
        · exact le_rfl
      total := htotal
      rotate := hrot
      reverse := fun w => by
        simp only [p_law, List.length_reverse, p.cyc_cyclicSeries_reverse hc w]
      proper := fun i w => by
        have h2 : 2 ≤ (i :: i :: w).length := by simp
        simp only [p_law, h2, ↓reduceIte, p.cyc_cyclicSeries_proper hc i w, zero_div]
      symmetric := fun e w => by
        simp only [p_law, List.length_map, ← cyc_relabel e (p.cyclicSeries C) w,
          p.relabel_cyclicSeries hc e]
      independent := fun blocks hgap hlen =>
        kmarginal_cycle (mallowsColoring_nil q p.t)
          (fun hg => sumGap_mallowsColoring hk hq p.pos p.lt htune hg)
          (fun hg => hhole hg)
          blocks hgap hlen }⟩

end KMarginalLaws

end TruthMines.Results.CycleColoring
