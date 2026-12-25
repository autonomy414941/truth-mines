module

public import TruthMines.Results.LinearUniformity.Scales

/-!
# Weighted examples

The first nonzero block selects a weight. Uniformity forces the image in this
block, punctured at zero, to be monochromatic. Its small cardinality then
allows a second application of the fiber estimate with little loss.
-/

@[expose] public section

open Module Finset
open scoped Classical
noncomputable section
namespace TruthMines.Results.LinearUniformity

abbrev Boxes (k T : ℕ) := (i : Index k T) → Cube (dim i)

variable {k T : ℕ}

def price (i : Index k T) (b : Bool) : ℕ :=
  32 * tag i + if b then T else 0

lemma price_gap (i j : Index k T) (hij : i < j) (b c : Bool) :
    price i b + 32 * 2 ^ level i ≤ price j c ∨
    price j c + 32 * 2 ^ level i ≤ price i b := by
  have hi := tag_bounds i
  have hj := tag_bounds j
  have h := tag_gap i j hij
  cases b <;> cases c <;> simp only [price, Bool.false_eq_true, ↓reduceIte] <;> omega

def color (i : Index k T) := (coloring _ _ (level_width i)).choose

def weight (x : Boxes k T) : ℕ :=
  if h : (univ.filter fun i => x i ≠ 0).Nonempty then
    let i := (univ.filter fun i => x i ≠ 0).min' h
    price i (color i (x i))
  else 2*T

lemma weight_le (x : Boxes k T) : weight x ≤ 2*T := by
  have hprice (i : Index k T) (b : Bool) : price i b ≤ 2*T := by
    have := tag_bounds i
    unfold price
    split <;> omega
  unfold weight
  split
  · apply hprice
  · exact le_rfl

@[simp] lemma weight_zero : weight (0 : Boxes k T) = 2*T := by simp [weight]

lemma weight_eq (x : Boxes k T) (i : Index k T) (h : x i ≠ 0)
    (hprev : ∀ j < i, x j = 0) : weight x = price i (color i (x i)) := by
  let S := univ.filter (fun j => x j ≠ 0)
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
  have hn : S.Nonempty := ⟨i, hi⟩
  have he : S.min' hn = i := le_antisymm (min'_le S i hi)
    (le_of_not_gt fun hlt => (mem_filter.mp (min'_mem _ hn)).2 (hprev _ hlt))
  rw [weight, dite_eq_left hn]
  exact congrArg (fun j => price j (color j (x j))) he

private lemma first_index {E : Type} (P : E → Boxes k T) (D : E → Prop)
    (h : ∃ z, D z ∧ P z ≠ 0) :
    ∃ (i : Index k T) (z : E), D z ∧ P z i ≠ 0 ∧
      ∀ x, D x → ∀ j < i, P x j = 0 := by
  let S := univ.filter (fun i => ∃ z, D z ∧ P z i ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨z, hd, hz⟩ := h
    obtain ⟨i, hi⟩ : ∃ i, P z i ≠ 0 := by
      by_contra! h'
      exact hz (funext h')
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, z, hd, hi⟩⟩
  obtain ⟨z, hd, hz⟩ := (mem_filter.mp (S.min'_mem hs)).2
  refine ⟨S.min' hs, z, hd, hz, fun x hx j hj => ?_⟩
  by_contra h'
  exact hj.not_ge (min'_le _ j (mem_filter.mpr ⟨mem_univ _, x, hx, h'⟩))

variable {E : Type} [AddCommGroup E] [Module F E] [Fintype E]

private lemma nonzero_bit {d : ℕ} {x : Cube d} (h : x ≠ 0) : ∃ j, x j ≠ 0 := by
  by_contra! h'
  exact h (funext h')

def cutoff (k : ℕ) := 2 ^ (2 ^ (k+4))

lemma cube_bound (i : Index k T) :
    Fintype.card (Cube (dim i)) ≤ cutoff k := by
  rw [card_cube]
  exact Nat.pow_le_pow_right (by decide) (dim_bound i)

private lemma same_color {i : Index k T} {b c : Bool} {a : ℝ} (hT : 8 * cutoff k ^ 2 < T)
    (hb : |a - price i b| ≤ (cutoff k : ℝ)^2 * 4)
    (hc : |a - price i c| ≤ (cutoff k : ℝ)^2 * 4) : b = c := by
  have ht : 8 * (cutoff k : ℝ)^2 < T := by exact_mod_cast hT
  rw [abs_le] at hb hc
  cases b <;> cases c <;> first | rfl | (simp [price] at hb hc; linarith)

lemma obstruction (hT : 8 * cutoff k ^ 2 < T) (P : E →ₗ[F] Boxes k T)
    (hu : Uniform (fun x => (weight (P x) : ℝ)) 4) : ∀ x, P x = 0 := by
  by_contra! hf
  let f (x : E) := (weight (P x) : ℝ)
  let a := coeff f 0
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have hc : 1 ≤ cutoff k := Nat.one_le_pow _ _ (by decide)
  have he : ∃ z, True ∧ P z ≠ 0 := by simpa
  obtain ⟨i, z, -, hz, hprev⟩ := first_index P (fun _ => True) he
  let L (j : Index k T) : E →ₗ[F] Cube (dim j) := (LinearMap.proj j).comp P
  let A := L i
  let b := color i (A z)
  have hsmall (x : E) (hx : A x ≠ 0) :
      |a - price i (color i (A x))| ≤ (cutoff k : ℝ)^2 * 4 := by
    refine (hu.fiber_le h4 A x _ ?_).trans (mul_le_mul_of_nonneg_right ?_ h4)
    · intro y hy
      rw [← hy]
      exact congrArg Nat.cast (weight_eq (P y) i (show A y ≠ 0 by rw [hy]; exact hx) (hprev y trivial))
    · exact_mod_cast (cube_bound i).trans (by nlinarith : cutoff k ≤ cutoff k ^ 2)
  have hmono (x : E) (hx : A x ≠ 0) : color i (A x) = b :=
    same_color hT (hsmall x hx) (hsmall z hz)
  have hr : Fintype.card A.range ≤ 2 ^ level i := by
    have hh := (coloring _ _ (level_width i)).choose_spec A.range b
    have hc' : ∀ y ∈ A.range, y ≠ 0 → color i y = b := by
      rintro _ ⟨x, rfl⟩ hx
      exact hmono x hx
    convert hh hc' using 2
  obtain ⟨s, hs⟩ := nonzero_bit (show A z ≠ 0 from hz)
  have hb : |a - price i b| ≤ 2 * 4 := by
    have h := hu.fiber_le h4 ((LinearMap.proj s).comp A : E →ₗ[F] F) z
      (price i b) (by
        intro y hy
        have hn : A y ≠ 0 := fun hy0 => hs (by
          change A y s = A z s at hy
          rw [← hy, hy0]; rfl)
        rw [← hmono y hn]
        exact congrArg Nat.cast (weight_eq _ i hn (hprev y trivial)))
    simpa [F, ZMod.card] using h
  have hr' : (Fintype.card A.range : ℝ) ≤ 2 ^ level i := by exact_mod_cast hr
  have hp : (1 : ℝ) ≤ 2 ^ level i := one_le_pow₀ (by norm_num)
  by_cases tail : ∃ w, A w = 0 ∧ P w ≠ 0
  · obtain ⟨j, w, hw, hwj, hprev'⟩ := first_index P (fun x => A x = 0) tail
    have hij : i < j := lt_of_not_ge fun hji => hwj (by
      rcases hji.eq_or_lt with heq | hlt
      · subst j; exact hw
      · exact hprev w trivial _ hlt)
    let B := L j
    let c := color j (B w)
    have hsmall' (x : E) (hx : A x = 0) (hn : B x ≠ 0) :
        |a - price j (color j (B x))| ≤ (cutoff k : ℝ)^2 * 4 := by
      refine (hu.fiber_le h4 (A.prod B) x _ ?_).trans (mul_le_mul_of_nonneg_right ?_ h4)
      · intro y hy
        have hy₁ : A y = 0 := (congrArg Prod.fst hy).trans hx
        have hy₂ : B y = B x := congrArg Prod.snd hy
        rw [← hy₂]
        exact congrArg Nat.cast (weight_eq _ j (show B y ≠ 0 by rw [hy₂]; exact hn) (hprev' y hy₁))
      · rw [Fintype.card_prod, sq]
        exact_mod_cast Nat.mul_le_mul (cube_bound i) (cube_bound j)
    obtain ⟨t, ht⟩ := nonzero_bit (show B w ≠ 0 from hwj)
    have hd := hu.fiber_le h4 (A.rangeRestrict.prod ((LinearMap.proj t).comp B)) w
      (price j c) (by
        intro y hy
        have hy₁ : A y = 0 := (congrArg Subtype.val (congrArg Prod.fst hy)).trans hw
        have hy₂ : B y t = B w t := congrArg Prod.snd hy
        have hn : B y ≠ 0 := fun h => ht (by rw [← hy₂, h]; rfl)
        have hcol : color j (B y) = c := same_color hT (hsmall' y hy₁ hn) (hsmall' w hw hwj)
        rw [← hcol]
        exact congrArg Nat.cast (weight_eq _ j hn (hprev' y hy₁)))
    change |a - (price j c : ℝ)| ≤ _ at hd
    rw [Fintype.card_prod, show Fintype.card F = 2 from ZMod.card 2] at hd
    push_cast at hd
    rw [abs_le] at hb hd
    have gap : (price i b : ℝ) + 32 * 2 ^ level i ≤ price j c ∨
        (price j c : ℝ) + 32 * 2 ^ level i ≤ price i b := by exact_mod_cast (price_gap i j hij b c)
    rcases gap with h | h <;> linarith only [hb, hd, hr', hp, h]
  · have hd := hu.fiber h4 A.rangeRestrict A.surjective_rangeRestrict 0 ((2*T : ℕ) : ℝ) (by
      intro y hy
      have hy₁ : A y = 0 := by
        rw [map_zero] at hy
        exact congrArg Subtype.val hy
      have hy₂ : P y = 0 := by by_contra h; exact tail ⟨y, hy₁, h⟩
      rw [hy₂, weight_zero])
    have hh : price i b + 32 * 2 ^ level i ≤ 2 * T := by
      have := tag_bounds i
      unfold price
      split <;> omega
    have gap : (price i b : ℝ) + 32 * 2 ^ level i ≤ ((2 * T : ℕ) : ℝ) := by exact_mod_cast hh
    rw [abs_le] at hb hd
    change -_ ≤ a - _ ∧ a - _ ≤ _ at hd
    linarith only [hb, hd, gap, hr', hp]

end TruthMines.Results.LinearUniformity
