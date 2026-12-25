module

public import TruthMines.Results.PermutationArrays.Quadratic
import Mathlib.Tactic.Ring

/-!
# Four more rows for two new symbols

Select four blocks indexed by pairs (t,i) of bits. In their zero-translation
rows, exchange the center with position i and translate the two new symbols by t.
Each of the four possible new-to-new cells occurs once. Two further rows keep the
alphabets separate and translate the new symbols by t. On the old alphabet their
graphs pass through the two centers with that t, where the corresponding exchange
has removed the only possible old agreement.
-/

@[expose] public section

open Function Fintype Sum
open scoped Classical

namespace TruthMines.Results.PermutationArrays.Directions

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
variable {D : Directions K E}

namespace Slots

variable (S : D.Slots 2)

theorem at_center (a : K) : S.base a 0 (D.center a) = S.target a := by
  simp [base]

/-- A single exchange in the otherwise omitted zero-translation row. -/
noncomputable def exchange (a : K) (t i : Fin 2) : E ⊕ Fin 2 → E ⊕ Fin 2
  | inl x => if x = D.center a then inr (t + i) else inl (S.base a 0 x)
  | inr j => if j = i then inl (S.target a) else inr (t + j)

theorem exchange_injective (a : K) (t i : Fin 2) : Injective (S.exchange a t i) := by
  have h : S.exchange a t i =
      Sum.map (S.base a 0) (fun j => t + j) ∘ Equiv.swap (inl (D.center a)) (inr i) := by
    funext x
    cases x <;> simp [exchange, Equiv.swap_apply_def, apply_ite, at_center]
  rw [h]
  exact (Sum.map_injective.mpr
    ⟨affine_injective (D.slope_ne a) _, fun _ _ => add_left_cancel⟩).comp (Equiv.injective _)

private theorem center_injective (D : Directions K E) : Injective D.center :=
  fun _ _ h => (algebraMap K E).injective (mul_left_cancel₀ D.nz h)

private theorem target_injective : Injective S.target :=
  (algebraMap K E).injective.comp S.label.injective

theorem exchanges_apart {a c : K} (h : a ≠ c) {t i u j : Fin 2}
    (hne : (t, i) ≠ (u, j)) : AtMostOne (S.exchange a t i) (S.exchange c u j) := by
  have old {x : E} (hx : S.exchange a t i (inl x) = S.exchange c u j (inl x)) :
      S.base a 0 x = S.base c 0 x := by
    simp only [exchange] at hx
    split at hx <;> split at hx
    · exact (h (center_injective D (‹x = D.center a›.symm.trans ‹x = D.center c›))).elim
    · contradiction
    · contradiction
    · exact inl.inj hx
  have fresh (k : Fin 2) : S.exchange a t i (inr k) ≠ S.exchange c u j (inr k) := by
    intro hk
    simp only [exchange] at hk
    split at hk <;> split at hk
    · exact h (S.target_injective (inl.inj hk))
    · contradiction
    · contradiction
    · have he : t = u := add_right_cancel (inr.inj hk)
      have : i = j := by omega
      exact hne (Prod.ext he this)
  have sep : AtMostOne (S.base a 0) (S.base c 0) :=
    affine_apart (D.slope_injective.ne h) _ _
  rintro (x | k) (y | l) hx hy
  · exact congrArg inl (sep (old hx) (old hy))
  · exact (fresh l hy).elim
  · exact (fresh k hx).elim
  · exact (fresh k hx).elim

/-- The two possible kinds of agreement with an exchanged row are incompatible
within one block. Across blocks neither kind can occur. -/
theorem row_exchange (hr : 2 * 2 ≤ card K + 1) (a : K) (b : Eˣ) (c : K) (t i : Fin 2) :
    AtMostOne (S.row a b) (S.exchange c t i) := by
  have old {x : E} (hx : S.row a b (inl x) = S.exchange c t i (inl x)) :
      (x = D.center c ∧ S.pos a b (t + i) = D.center c) ∨
      S.base a b x = S.base c 0 x := by
    simp only [row, insertAll, exchange] at hx
    split at hx <;> split at hx
    · rename_i he hx'
      exact Or.inl ⟨hx', (congrArg (S.pos a b) (inr.inj hx)).symm.trans
        (he.choose_spec.trans hx')⟩
    · contradiction
    · contradiction
    · exact Or.inr (inl.inj hx)
  have fresh {k : Fin 2} (hk : S.row a b (inr k) = S.exchange c t i (inr k)) :
      k = i ∧ S.target a + S.v a b k = S.target c := by
    simp only [row, insertAll, exchange, displaced] at hk
    split at hk
    · exact ⟨‹k = i›, inl.inj hk⟩
    · contradiction
  by_cases ac : a = c
  · subst c
    have rule {x : E} (hx : S.row a b (inl x) = S.exchange a t i (inl x)) :
        x = D.center a ∧ D.Along (2 * (t + i).val + 1) b.val := by
      have ne : S.base a b x ≠ S.base a 0 x :=
        fun h => b.ne_zero (add_left_cancel (sub_left_inj.mp (add_left_cancel h)))
      obtain ⟨eq, hh⟩ := (old hx).resolve_right ne
      have hu : S.u a b (t + i) = 0 := add_left_cancel (hh.trans (add_zero _).symm)
      have hd := S.odd a b (t + i)
      rw [hu, mul_zero, zero_add] at hd
      exact ⟨eq, hd⟩
    have clash {x : E} {k : Fin 2}
        (hx : S.row a b (inl x) = S.exchange a t i (inl x))
        (hk : S.row a b (inr k) = S.exchange a t i (inr k)) : False := by
      have hz : D.slope a * S.u a b k + b.val = 0 :=
        add_left_cancel ((fresh hk).2.trans (add_zero _).symm)
      have hn := (rule hx).2
      have hneg : D.Along (2 * (t + i).val + 1) (D.slope a * S.u a b k) := by
        rw [eq_neg_of_add_eq_zero_left hz]
        obtain ⟨w, hw⟩ := hn
        exact ⟨-w, by rw [map_neg, mul_neg, ← hw]⟩
      rw [transverse hr a k (t + i) (S.even a b k) hneg, mul_zero, zero_add] at hz
      exact b.ne_zero hz
    rintro (x | k) (y | l) hx hy
    · exact congrArg inl ((rule hx).1.trans (rule hy).1.symm)
    · exact (clash hx hy).elim
    · exact (clash hy hx).elim
    · exact congrArg inr ((fresh hx).1.trans (fresh hy).1.symm)
  · have zero (j : ℕ) : D.Along j 0 := ⟨0, by rw [map_zero, mul_zero]⟩
    have rule {x : E} (hx : S.row a b (inl x) = S.exchange c t i (inl x)) :
        S.base a b x = S.base c 0 x := by
      rcases old hx with ⟨_, hk⟩ | he
      · exact (distinct_centers hr ac (t + i) (S.even a b (t + i)) (zero _)
          (hk.trans (add_zero _).symm)).elim
      · exact he
    have miss (k : Fin 2) : S.row a b (inr k) ≠ S.exchange c t i (inr k) :=
      fun hk => S.distinct_targets hr ac k (S.odd a b k) (zero _)
        ((fresh hk).2.trans (add_zero _).symm)
    have sep : AtMostOne (S.base a b) (S.base c 0) :=
      affine_apart (D.slope_injective.ne ac) _ _
    rintro (x | k) (y | l) hx hy
    · exact congrArg inl (sep (rule hx) (rule hy))
    · exact (miss l hy).elim
    · exact (miss k hx).elim
    · exact (miss k hx).elim

end Slots

private theorem unused_slope (D : Directions K E) (hq : 4 ≤ card K) (a w : K) :
    D.slope a ≠ algebraMap K E w * D.g⁻¹ := by
  intro h
  have he : D.slope a * D.g = algebraMap K E w := by rw [h, inv_mul_cancel_right₀ D.nz]
  have hs := D.scalar w
  rw [← he] at hs
  have hn := mul_ne_zero (D.slope_ne a) D.nz
  have hg : D.Along 1 D.g := by simpa using D.generator 1
  unfold slope at hs hn
  split at hs
  · rename_i ha
    rw [ite_eq_left ha] at hn
    have := hs.index ((D.generator 2).mul hg) (by omega) (by omega) hn
    omega
  · rename_i ha
    rw [ite_eq_right ha] at hn
    have := hs.index ((D.scalar a).mul hg) (by omega) (by omega) hn
    omega

namespace Slots

variable (S : D.Slots 2)

/-- Comparing a single exchange to a row with no exchange. When the two bit
translations coincide, the old permutations must intersect at the removed slot. -/
private theorem exchange_append (a : K) (t i u : Fin 2) (f : E → E)
    (sep : AtMostOne (S.base a 0) f)
    (hit : t = u → f (D.center a) = S.target a) :
    AtMostOne (S.exchange a t i) (Sum.map f (fun k => u + k)) := by
  have old {x : E} (h : S.exchange a t i (inl x) = Sum.map f (fun k => u + k) (inl x)) :
      x ≠ D.center a ∧ S.base a 0 x = f x := by
    simp only [exchange, map_inl] at h
    split at h
    · contradiction
    · exact ⟨‹_›, inl.inj h⟩
  have fresh {k : Fin 2} (h : S.exchange a t i (inr k) = Sum.map f (fun k => u + k) (inr k)) :
      k ≠ i ∧ t = u := by
    simp only [exchange, map_inr] at h
    split at h
    · contradiction
    · exact ⟨‹_›, add_right_cancel (inr.inj h)⟩
  have clash {x : E} (hx : x ≠ D.center a ∧ S.base a 0 x = f x) (eq : t = u) : False :=
    hx.1 (sep hx.2 ((S.at_center a).trans (hit eq).symm))
  rintro (x | k) (y | l) hx hy
  · exact congrArg inl (sep (old hx).2 (old hy).2)
  · exact (clash (old hx) (fresh hy).2).elim
  · exact (clash (old hy) (fresh hx).2).elim
  · have := (fresh hx).1
    have := (fresh hy).1
    exact congrArg inr (by omega)

end Slots

/-- The two unexchanged rows use opposite slopes. In characteristic two they
have equal slopes and distinct intercepts. -/
theorem assemble_pair (D : Directions K E) [Fintype E] (hc : card E = card K ^ 2)
    (hq : 4 ≤ card K) : HasArray (card K ^ 2 + 2) (card K * (card K ^ 2 - 1) + 6) := by
  obtain ⟨idx⟩ := Embedding.nonempty_of_card_le
    (show card (Fin 2 × Fin 2) ≤ card K by simpa [card_prod] using hq)
  let a := idx (1, 0)
  let c := idx (1, 1)
  have hr : 2 * 2 ≤ card K + 1 := by omega
  obtain ⟨S, hs⟩ := D.slots_exist hc hr (Equiv.swap a c)
  let slope (t : Fin 2) := algebraMap K E (if t = 0 then 1 else -1) * D.g⁻¹
  let offset (t : Fin 2) := if t = 0 then (0 : E) else algebraMap K E (a + c)
  let f (t : Fin 2) (x : E) := slope t * x + offset t
  have nz (t : Fin 2) : slope t ≠ 0 := by
    apply mul_ne_zero _ (inv_ne_zero D.nz)
    exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr (by split <;> simp)
  have hit (t i : Fin 2) : f t (D.center (idx (t, i))) = S.target (idx (t, i)) := by
    unfold f slope offset center Slots.target
    rw [hs, mul_assoc, inv_mul_cancel_left₀ D.nz]
    by_cases ht : t = 0
    · subst t
      have ha : idx (0, i) ≠ a := idx.injective.ne (by simp)
      have hc' : idx (0, i) ≠ c := idx.injective.ne (by simp)
      simp [Equiv.swap_apply_of_ne_of_ne ha hc']
    · have : t = 1 := by omega
      subst t
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · change _ = algebraMap K E (Equiv.swap a c a)
        rw [Equiv.swap_apply_left]
        simp [a]
      · change _ = algebraMap K E (Equiv.swap a c c)
        rw [Equiv.swap_apply_right]
        simp [c]
  let plain (t : Fin 2) := Sum.map (f t) (fun k => t + k)
  let exceptional (z : Fin 2 × Fin 2) := S.exchange (idx z) z.1 z.2
  have mixed (z : Fin 2 × Fin 2) (t : Fin 2) : AtMostOne (exceptional z) (plain t) :=
    S.exchange_append _ _ _ _ _ (affine_apart (unused_slope D hq _ _) _ _)
      (fun eq => eq ▸ hit z.1 z.2)
  have apart {t u : Fin 2} (h : t ≠ u) : AtMostOne (f t) (f u) := by
    by_cases eq : slope t = slope u
    · intro x _ hx _
      unfold f at hx
      rw [eq] at hx
      have he := add_left_cancel hx
      have hf : f t = f u := by
        funext y
        unfold f
        rw [eq, he]
      have hf' : f 0 = f 1 := by
        by_cases ht : t = 0
        · rwa [ht, show u = 1 by omega] at hf
        · rw [show u = 0 by omega, show t = 1 by omega] at hf
          exact hf.symm
      have ha : f 0 (D.center a) = algebraMap K E a := by
        simp [f, slope, offset, center, inv_mul_cancel_left₀ D.nz]
      have hc' : f 1 (D.center a) = algebraMap K E c := by
        have hhit := hit 1 0
        rw [Slots.target, hs, show idx (1, 0) = a from rfl, Equiv.swap_apply_left] at hhit
        exact hhit
      rw [hf', hc'] at ha
      exact (idx.injective.ne (by decide : ((1, 1) : Fin 2 × Fin 2) ≠ (1, 0))
        ((algebraMap K E).injective ha)).elim
    · exact affine_apart eq _ _
  refine S.complete hr hc (I := (Fin 2 × Fin 2) ⊕ Fin 2)
    (by rw [card_sum, card_prod, card_fin]) (Sum.elim exceptional plain) ?_ ?_ ?_
  · rintro (z | t)
    · exact S.exchange_injective _ _ _
    · exact Sum.map_injective.mpr ⟨affine_injective (nz t) _, fun _ _ => add_left_cancel⟩
  · rintro (z | t) (w | u) h
    · have ne : z ≠ w := fun e => h (congrArg inl e)
      exact S.exchanges_apart (idx.injective.ne ne) ne
    · exact mixed _ _
    · exact (mixed _ _).symm
    · have ne : t ≠ u := fun e => h (congrArg inr e)
      have miss (k : Fin 2) : plain t (inr k) ≠ plain u (inr k) :=
        fun e => ne (add_right_cancel (inr.inj e))
      rintro (x | k) (y | l) hx hy
      · exact congrArg inl (apart ne (inl.inj hx) (inl.inj hy))
      · exact (miss l hy).elim
      · exact (miss k hx).elim
      · exact (miss k hx).elim
  · rintro b d (z | t)
    · exact S.row_exchange hr _ _ _ _ _
    · exact insertAll_vs_append (affine_apart (unused_slope D hq b _) _ _) _

end TruthMines.Results.PermutationArrays.Directions

namespace TruthMines.Results.PermutationArrays

/-- For two extra symbols, four exchanged rows can coexist with both appended rows. -/
theorem quadratic_pair_aux {q : ℕ} (hq : IsPrimePow q) (hsize : 4 ≤ q) :
    HasArray (q ^ 2 + 2) (q * (q ^ 2 - 1) + 6) := by
  obtain ⟨K, E, _, _, _, _, _, hK, hE, ⟨D⟩⟩ := Directions.of_prime_power hq
  rw [← hK] at hsize ⊢
  exact D.assemble_pair hE hsize

end TruthMines.Results.PermutationArrays
