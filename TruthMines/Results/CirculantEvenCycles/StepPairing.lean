module

import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.ZMod.Basic

/-!
# Pairing generators by their additive orders

Sort the steps by increasing gcd with the order and match the two halves.
If some matched gcds coincide, every pair meets that same gcd class.
Otherwise each pair gcd is a proper divisor of the larger of its two gcds.
Either observation will suffice to pack the resulting components.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CirculantEvenCycles

variable {n r : ℕ}

/-- The two ways of controlling block lengths. The first uses a common coarsening
and the second bounds the sum of any two lengths. -/
def WidthCondition (n : ℕ) (d : Fin r → ℕ) : Prop :=
  ∃ G : ℕ, G * (16 * (r-1)) < n ∧
    ((G ∣ n ∧ ∀ i, d i ∣ G) ∨ ∀ i, 2 * d i ≤ G)

private theorem double_le_of_proper_dvd {x y : ℕ} (hd : x ∣ y) (hlt : x < y) :
    2 * x ≤ y := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 2 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_left x (show k ≤ 1 by omega)
    simp at this
    omega
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ hk

variable [NeZero n]

theorem step_order_iff {a t : ℕ} :
    t < addOrderOf (a : ZMod n) ↔ n.gcd a * t < n := by
  rw [ZMod.addOrderOf_coe a (NeZero.ne n)]
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left n a)
  exact (Nat.mul_lt_mul_left (Nat.gcd_pos_of_pos_left a (NeZero.pos n))).symm.trans
    (by rw [he])

omit [NeZero n] in
private theorem opposite_widths (hr : 1 ≤ r)
    (w : Fin (2*r) → ℕ) (hw : Monotone w)
    (hp : ∀ i, 0 < w i) (hd : ∀ i, w i ∣ n)
    (d : Fin r → ℕ)
    (hl : ∀ i, d i ∣ w ⟨i.val, by omega⟩)
    (hu : ∀ i, d i ∣ w ⟨i.val + r, by omega⟩)
    (h : (∀ i, w i * (16 * (r-1)) < n) ∨
      ∀ i : Fin r, w ⟨i.val, by omega⟩ * (32 * (r-1)) < n) :
    WidthCondition n d := by
  let L (i : Fin r) : Fin (2*r) := ⟨i.val, by omega⟩
  let U (i : Fin r) : Fin (2*r) := ⟨i.val + r, by omega⟩
  rcases h with hall | hhalf
  · by_cases eq : ∃ i, w (L i) = w (U i)
    · obtain ⟨i, hi⟩ := eq
      refine ⟨w (L i), hall _, Or.inl ⟨hd _, ?_⟩⟩
      intro j
      rcases le_total i j with hij | hji
      · have he : w (L j) = w (L i) := le_antisymm
          ((hw (show L j ≤ U i by simp only [L, U, Fin.mk_le_mk]; omega)).trans_eq hi.symm)
          (hw (show L i ≤ L j from hij))
        rw [← he]
        exact hl j
      · have he : w (U j) = w (L i) := le_antisymm
          ((hw (show U j ≤ U i by simp only [U, Fin.mk_le_mk]; omega)).trans_eq hi.symm)
          (hw (show L i ≤ U j by simp only [L, U, Fin.mk_le_mk]; omega))
        rw [← he]
        exact hu j
    · let last : Fin (2*r) := ⟨2*r-1, by omega⟩
      refine ⟨w last, hall _, Or.inr fun i => ?_⟩
      have hlt : w (L i) < w (U i) := lt_of_le_of_ne
        (hw (by simp only [L,U,Fin.mk_le_mk]; omega)) (fun he => eq ⟨i, he⟩)
      have hdi : d i ≤ w (L i) := Nat.le_of_dvd (hp _) (hl i)
      exact (double_le_of_proper_dvd (hu i) (hdi.trans_lt hlt)).trans
        (hw (by simp only [last,Fin.mk_le_mk]; omega))
  · let mid : Fin r := ⟨r-1, by omega⟩
    refine ⟨2 * w (L mid), ?_, Or.inr fun i => Nat.mul_le_mul_left _ ?_⟩
    · rw [mul_comm 2, mul_assoc, ← mul_assoc 2]
      exact hhalf mid
    · exact (Nat.le_of_dvd (hp _) (hl i)).trans
        (hw (by simp only [L,mid,Fin.mk_le_mk]; omega))

/-- If every step has order above `16(r-1)`, or half have order above
`32(r-1)`, the set has a pairing suitable for the block construction. -/
theorem exists_step_pairing (hr : 1 ≤ r) (S : Finset ℕ) (hs : S.card = 2*r)
    (h : (∀ x ∈ S, 16 * (r-1) < addOrderOf (x : ZMod n)) ∨
      r ≤ (S.filter fun x : ℕ => 32 * (r-1) < addOrderOf (x : ZMod n)).card) :
    ∃ a b : Fin r → ℕ,
      (∀ i, a i < b i) ∧
      (∀ x, x ∈ S ↔ ∃ i, x = a i ∨ x = b i) ∧
      (∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j) ∧
      WidthCondition n (fun i => n.gcd ((a i).gcd (b i))) := by
  let e := S.orderEmbOfFin hs
  let key (i : Fin (2*r)) := n.gcd (e i)
  let f (i : Fin (2*r)) := e (Tuple.sort key i)
  have hinj : Function.Injective f := e.injective.comp (Tuple.sort key).injective
  have hmem (i) : f i ∈ S := S.orderEmbOfFin_mem hs _
  have hon (x) (hx : x ∈ S) : ∃ i, f i = x := by
    have hx' : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S hs]; exact hx
    obtain ⟨i, rfl⟩ := hx'
    exact ⟨(Tuple.sort key).symm i, by simp [f]⟩
  let w (i) := n.gcd (f i)
  have hw : Monotone w := Tuple.monotone_sort key
  let u (i : Fin r) := f ⟨i.val, by omega⟩
  let v (i : Fin r) := f ⟨i.val + r, by omega⟩
  let a (i) := min (u i) (v i)
  let b (i) := max (u i) (v i)
  have choice (i x) : (x = a i ∨ x = b i) ↔ (x = u i ∨ x = v i) := by
    dsimp only [a,b]
    rcases le_total (u i) (v i) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, or_comm]
  refine ⟨a,b,?_,?_,?_,?_⟩
  · intro i
    have hne : u i ≠ v i := by
      intro he
      have := congrArg Fin.val (hinj he)
      dsimp only at this
      omega
    dsimp only [a,b]
    rcases lt_or_gt_of_ne hne with hi | hi
    · rwa [min_eq_left hi.le, max_eq_right hi.le]
    · rwa [min_eq_right hi.le, max_eq_left hi.le]
  · intro x
    simp_rw [choice]
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := hon x hx
      by_cases hi : i.val < r
      · exact ⟨⟨i.val, hi⟩, Or.inl rfl⟩
      · exact ⟨⟨i.val-r, by omega⟩, Or.inr (congrArg f (Fin.ext (by dsimp; omega)))⟩
    · rintro ⟨i, rfl | rfl⟩ <;> exact hmem _
  · intro i j hij
    have aux (x y) (hx : x = a i ∨ x = b i) (hy : y = a j ∨ y = b j) : x ≠ y := by
      have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
      rcases (choice _ _).mp hx with rfl | rfl <;>
        rcases (choice _ _).mp hy with rfl | rfl <;>
        intro he <;> have he' := congrArg Fin.val (hinj he) <;> dsimp only at he' <;> omega
    exact ⟨aux _ _ (.inl rfl) (.inl rfl), aux _ _ (.inl rfl) (.inr rfl),
      aux _ _ (.inr rfl) (.inl rfl), aux _ _ (.inr rfl) (.inr rfl)⟩
  · have divides (i x) (hx : x = u i ∨ x = v i) :
        n.gcd ((a i).gcd (b i)) ∣ n.gcd x := by
      refine Nat.dvd_gcd (Nat.gcd_dvd_left ..) (dvd_trans (Nat.gcd_dvd_right ..) ?_)
      rcases (choice _ _).mpr hx with rfl | rfl
      · exact Nat.gcd_dvd_left ..
      · exact Nat.gcd_dvd_right ..
    refine opposite_widths hr w hw (fun i => Nat.gcd_pos_of_pos_left _ (NeZero.pos n))
      (fun i => Nat.gcd_dvd_left ..) _ (fun i => divides i _ (.inl rfl))
      (fun i => divides i _ (.inr rfl)) ?_
    rcases h with hall | hhalf
    · exact Or.inl fun i => step_order_iff.mp (hall _ (hmem i))
    · right
      let p (x : ℕ) := 32 * (r-1) < addOrderOf (x : ZMod n)
      have card : (Finset.univ.filter fun i => p (f i)).card = (S.filter p).card := by
        refine Finset.card_bij (fun i _ => f i) ?_ (fun _ _ _ _ he => hinj he) ?_
        · exact fun i hi => Finset.mem_filter.mpr ⟨hmem i, (Finset.mem_filter.mp hi).2⟩
        · intro x hx
          obtain ⟨hxS, hpx⟩ := Finset.mem_filter.mp hx
          obtain ⟨i, rfl⟩ := hon x hxS
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpx⟩, rfl⟩
      intro i
      have mono : ∀ i j, j ≤ i → p (f i) → p (f j) := by
        intro i j hji hi
        exact step_order_iff.mpr ((Nat.mul_le_mul_right _ (hw hji)).trans_lt
          (step_order_iff.mp hi))
      apply (step_order_iff (n := n) (a := f ⟨i.val, by omega⟩)).mp
      apply (Fin.lt_card_filter_univ_iff_apply_of_imp (fun i => p (f i)) mono).mp
      rw [card]
      exact i.isLt.trans_le hhalf

end TruthMines.Results.CirculantEvenCycles
