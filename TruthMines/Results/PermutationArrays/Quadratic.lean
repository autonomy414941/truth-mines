module

public import TruthMines.Results.PermutationArrays.Directions
public import TruthMines.Results.PermutationArrays.Extension
import Mathlib.Tactic.Ring

/-!
# A quadratic extension construction for permutation arrays

Write `q` for the size of the base field. The old alphabet is its quadratic
extension. For each of q slopes, use all nonzero translations relative to a pair
of fixed centers. At a position agreement the translation difference lies in
the value direction. At a value agreement it lies in the image of the position
direction. These directions are all distinct for a fixed slope.

A spare slope carries an arbitrary permutation array on the new symbols.
-/

@[expose] public section

open Function Fintype Sum

namespace TruthMines.Results.PermutationArrays

section Affine

variable {E : Type*} [Field E]

theorem affine_injective {a : E} (ha : a ≠ 0) (b : E) :
    Injective (fun x => a * x + b) :=
  fun _ _ h => mul_left_cancel₀ ha (add_right_cancel h)

theorem affine_apart {a a' : E} (ha : a ≠ a') (b b' : E) :
    AtMostOne (fun x => a * x + b) (fun x => a' * x + b') := by
  intro x y hx hy
  dsimp only at hx hy
  have h : (a - a') * (x - y) = 0 := by
    calc
      _ = (a * x + b) - (a * y + b) - ((a' * x + b') - (a' * y + b')) := by ring
      _ = 0 := by rw [hx, hy, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ha))

end Affine

namespace Directions

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] {r : ℕ}
variable (D : Directions K E)

/-- Center of the possible positions in the block indexed by `a`. -/
def center (a : K) : E := D.g * algebraMap K E a

/-- Coordinates relative to the two centers for every inserted symbol. -/
structure Slots (r : ℕ) where
  label : Equiv.Perm K
  u : K → Eˣ → Fin r → E
  even : ∀ a b i, D.Along (2 * i.val) (u a b i)
  odd : ∀ a b i, D.Along (2 * i.val + 1) (D.slope a * u a b i + b.val)

theorem slots_exist [Fintype E] (hc : card E = card K ^ 2) (hr : 2 * r ≤ card K + 1)
    (label : Equiv.Perm K) : ∃ S : D.Slots r, S.label = label := by
  have h := fun a (b : Eˣ) (j : Fin r) => decompose hc hr D a b.val j
  exact ⟨⟨label, fun a b j => (h a b j).choose, fun a b j => (h a b j).choose_spec.1,
    fun a b j => (h a b j).choose_spec.2⟩, rfl⟩

namespace Slots

variable {D} (S : D.Slots r)

/-- The value centers may be indexed by any permutation of the base field. -/
def target (a : K) : E := algebraMap K E (S.label a)

/-- Old permutation with the given displacement from the value center at `center a`. -/
noncomputable def base (a : K) (b x : E) : E :=
  D.slope a * x + (S.target a + b - D.slope a * D.center a)

/-- The old position reserved for an insertion. -/
def pos (a : K) (b : Eˣ) (i : Fin r) : E := D.center a + S.u a b i

/-- The displaced value relative to its center. -/
noncomputable def v (a : K) (b : Eˣ) (i : Fin r) : E := D.slope a * S.u a b i + b.val

theorem displaced (a : K) (b : Eˣ) (i : Fin r) :
    S.base a b (S.pos a b i) = S.target a + S.v a b i := by
  unfold base pos v
  ring

variable (hr : 2 * r ≤ card K + 1)
include hr

/-- All the lines in each pencil go through its center. A repeated slot would
force both coordinates to vanish, which only happens for zero translation. -/
theorem pos_injective (a : K) (b : Eˣ) : Injective (S.pos a b) := by
  intro i j h
  have hu : S.u a b i = S.u a b j := add_left_cancel h
  by_cases hz : S.u a b i = 0
  · have hz' := hu.symm.trans hz
    have hi := S.odd a b i
    have hj := S.odd a b j
    rw [hz, mul_zero, zero_add] at hi
    rw [hz', mul_zero, zero_add] at hj
    have := hi.index hj (by omega) (by omega) b.ne_zero
    exact Fin.ext (by omega)
  · have hj := S.even a b j
    rw [← hu] at hj
    have := (S.even a b i).index hj (by omega) (by omega) hz
    exact Fin.ext (by omega)

omit S in
theorem distinct_centers {a c : K} (ha : a ≠ c) (i : Fin r) {x y : E}
    (hx : D.Along (2 * i.val) x) (hy : D.Along (2 * i.val) y) :
    D.center a + x ≠ D.center c + y := by
  intro h
  have hc : D.center a - D.center c = y - x := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact h.trans (add_comm _ _)
  have hdir : D.Along 1 (D.center a - D.center c) :=
    ⟨a - c, by rw [pow_one, map_sub, mul_sub]; rfl⟩
  have hn : D.center a - D.center c ≠ 0 :=
    sub_ne_zero.mpr (fun eq => ha ((algebraMap K E).injective (mul_left_cancel₀ D.nz eq)))
  rw [hc] at hdir hn
  have := hdir.index (hy.sub hx) card_pos (by omega) hn
  omega

theorem distinct_targets {a c : K} (ha : a ≠ c) (i : Fin r) {x y : E}
    (hx : D.Along (2 * i.val + 1) x) (hy : D.Along (2 * i.val + 1) y) :
    S.target a + x ≠ S.target c + y := by
  intro h
  have hc : S.target a - S.target c = y - x := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact h.trans (add_comm _ _)
  have hdir : D.Along 0 (S.target a - S.target c) :=
    (D.scalar _).sub (D.scalar _)
  have hn : S.target a - S.target c ≠ 0 :=
    sub_ne_zero.mpr ((algebraMap K E).injective.ne (S.label.injective.ne ha))
  rw [hc] at hdir hn
  have := hdir.index (hy.sub hx) (by omega) (by omega) hn
  omega

theorem between {a c : K} (ha : a ≠ c) (b d : Eˣ) :
    AtMostOne (insertAll (S.base a b) (S.pos a b)) (insertAll (S.base c d) (S.pos c d)) := by
  refine insertAll_between ?_ ?_ ?_
  · exact affine_apart (D.slope_injective.ne ha) _ _
  · exact fun i => distinct_centers hr ha i (S.even a b i) (S.even c d i)
  · intro i
    rw [displaced, displaced]
    exact S.distinct_targets hr ha i (S.odd a b i) (S.odd c d i)

omit hr in
private theorem same_position {a : K} {b d : Eˣ} {i : Fin r}
    (h : S.pos a b i = S.pos a d i) : D.Along (2 * i.val + 1) (d.val - b.val) := by
  have hu : S.u a b i = S.u a d i := add_left_cancel h
  have hdir := (S.odd a d i).sub (S.odd a b i)
  rwa [hu, add_sub_add_left_eq_sub] at hdir

omit hr in
private theorem same_value {a : K} {b d : Eˣ} {i : Fin r}
    (h : S.base a b (S.pos a b i) = S.base a d (S.pos a d i)) :
    D.slope a * (S.u a b i - S.u a d i) = d.val - b.val := by
  rw [displaced, displaced] at h
  rw [mul_sub, sub_eq_sub_iff_add_eq_add]
  exact (add_left_cancel h : S.v a b i = S.v a d i).trans (add_comm _ _)

theorem within (a : K) {b d : Eˣ} (h : b ≠ d) :
    AtMostOne (insertAll (S.base a b) (S.pos a b)) (insertAll (S.base a d) (S.pos a d)) := by
  have hn : d.val - b.val ≠ 0 := sub_ne_zero.mpr (fun he => h (Units.ext he.symm))
  apply insertAll_within
  · intro x he
    exact h (Units.ext (add_left_cancel (sub_left_inj.mp (add_left_cancel he))))
  · intro i j hi hj
    have := (S.same_position hi).index (S.same_position hj) (by omega) (by omega) hn
    exact Fin.ext (by omega)
  · intro i j hi hj
    have ei := S.same_value hi
    have ej := S.same_value hj
    have hu := mul_left_cancel₀ (D.slope_ne a) (ei.trans ej.symm)
    have hd := (S.even a b j).sub (S.even a d j)
    rw [← hu] at hd
    have ne : S.u a b i - S.u a d i ≠ 0 := by
      intro he
      rw [he, mul_zero] at ei
      exact hn ei.symm
    have := ((S.even a b i).sub (S.even a d i)).index hd (by omega) (by omega) ne
    exact Fin.ext (by omega)
  · intro i j hi hj
    have ei := S.same_position hi
    have ej := S.same_value hj
    rw [← ej] at ei
    have hu := transverse hr a j i ((S.even a b j).sub (S.even a d j)) ei
    rw [hu, mul_zero] at ej
    exact hn ej.symm

/-- The ordinary rows, with all new symbols inserted. -/
noncomputable def row (a : K) (b : Eˣ) := insertAll (S.base a b) (S.pos a b)

/-- Adjoin any auxiliary rows satisfying the required comparisons. -/
theorem complete [Fintype E] (hc : card E = card K ^ 2) {I : Type*} [Fintype I] {m : ℕ}
    (hm : card I = m) (extra : I → E ⊕ Fin r → E ⊕ Fin r)
    (inj : ∀ i, Injective (extra i)) (sep : ∀ ⦃i j⦄, i ≠ j → AtMostOne (extra i) (extra j))
    (mixed : ∀ a b i, AtMostOne (S.row a b) (extra i)) :
    HasArray (card K ^ 2 + r) (card K * (card K ^ 2 - 1) + m) := by
  classical
  have hq : 1 < card K := Fintype.one_lt_card
  have hq' : 4 ≤ card K ^ 2 := Nat.pow_le_pow_left hq 2
  refine hasArray_of_rows (X := E ⊕ Fin r) (I := (K × Eˣ) ⊕ I) ?_ ?_ (by omega)
    (Sum.elim (fun z => S.row z.1 z.2) extra) ?_ ?_
  · rw [card_sum, hc, card_fin]
  · rw [card_sum, card_prod, card_units, hc, hm]
  · rintro (⟨a, b⟩ | i)
    · exact insertAll_injective (affine_injective (D.slope_ne a) _) (S.pos_injective hr a b)
    · exact inj i
  · rintro (⟨a, b⟩ | i) (⟨c, d⟩ | j) ne
    · by_cases eq : a = c
      · subst c
        exact S.within hr a (fun hbd : b = d => ne (by rw [hbd]))
      · exact S.between hr eq b d
    · exact mixed _ _ _
    · exact (mixed _ _ _).symm
    · exact sep (fun h => ne (congrArg inr h))

end Slots

/-- Combine the inserted blocks with a residual array on the new symbols. -/
theorem assemble (D : Directions K E) [Fintype E] (hc : card E = card K ^ 2)
    (hr : 2 * r ≤ card K + 1) (hr' : 2 ≤ r) {m : ℕ} (h : HasArray r m) :
    HasArray (card K ^ 2 + r) (card K * (card K ^ 2 - 1) + m) := by
  classical
  obtain ⟨S, _⟩ := D.slots_exist hc hr (Equiv.refl K)
  obtain ⟨hm, C, size, sep⟩ := h.rows hr'
  have le : card C ≤ card E := by
    rw [card_coe, size, hc]
    exact hm.trans (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨offset⟩ := Embedding.nonempty_of_card_le le
  let extra (σ : C) := Sum.map (fun x => D.g * x + offset σ) σ.val
  refine S.complete hr hc ((card_coe C).trans size) extra ?_ ?_ ?_
  · exact fun σ => Sum.map_injective.mpr ⟨affine_injective D.nz _, σ.val.injective⟩
  · intro σ τ hστ
    have diff (x : E) : D.g * x + offset σ ≠ D.g * x + offset τ :=
      fun he => hστ (offset.injective (add_left_cancel he))
    rintro (x | i) (y | j) hx hy
    · exact (diff x (inl.inj hx)).elim
    · exact (diff x (inl.inj hx)).elim
    · exact (diff y (inl.inj hy)).elim
    · exact congrArg inr (sep hστ (inr.inj hx) (inr.inj hy))
  · exact fun a _ _ => insertAll_vs_append (affine_apart (D.spare a) _ _) _

end Directions

variable {q r m : ℕ}

/-- Every prime-power alphabet admits the full affine array. -/
theorem affine_array (hq : IsPrimePow q) : HasArray q (q * (q - 1)) := by
  classical
  have hq' := hq.two_le
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  let : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let K := GaloisField p k
  let := Fintype.ofFinite K
  have hc : card K = p ^ k := card_eq_nat_card.trans (GaloisField.card p k hk.ne')
  refine hasArray_of_rows (I := K × Kˣ) hc (by rw [card_prod, card_units, hc]) hq'
    (fun z x => z.2.val * x + z.1) (fun z => affine_injective z.2.ne_zero _) ?_
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  by_cases he : b.val = d.val
  · have : b = d := Units.ext he
    subst d
    intro x _ hx _
    exact (h (Prod.ext (add_left_cancel hx) rfl)).elim
  · exact affine_apart he a c

/-- Translations on a cyclic alphabet work for any length. -/
theorem translation_array (hr : 2 ≤ r) : HasArray r r := by
  let : NeZero r := ⟨by omega⟩
  refine hasArray_of_rows (ZMod.card r) (ZMod.card r) hr
    (fun i x => x + i) (fun _ _ _ h => add_right_cancel h) ?_
  intro i j h x _ hx _
  exact (h (add_left_cancel hx)).elim

/-- If `q` is a prime power and `2 ≤ r ≤ (q + 1)/2`, then
`M(q² + r, q² + r - 1) ≥ q(q² - 1) + M(r, r - 1)`.
The input array on the new symbols can be arbitrary. -/
theorem quadratic_extension_aux (hq : IsPrimePow q) (hr : 2 ≤ r) (hsize : 2 * r ≤ q + 1)
    (h : HasArray r m) : HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + m) := by
  obtain ⟨K, E, _, _, _, _, _, hK, hE, ⟨D⟩⟩ := Directions.of_prime_power hq
  rw [← hK] at hsize ⊢
  exact D.assemble hE hsize hr h

/-- The explicit bound for every offset in the interval. -/
theorem quadratic_translation_aux (hq : IsPrimePow q) (hr : 2 ≤ r) (hsize : 2 * r ≤ q + 1) :
    HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + r) :=
  quadratic_extension_aux hq hr hsize (translation_array hr)

/-- Use all affine rows on the extra symbols when their number is a prime power. -/
theorem quadratic_affine_aux (hq : IsPrimePow q) (hr : IsPrimePow r) (hsize : 2 * r ≤ q + 1) :
    HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + r * (r - 1)) :=
  quadratic_extension_aux hq hr.two_le hsize (affine_array hr)

end TruthMines.Results.PermutationArrays
