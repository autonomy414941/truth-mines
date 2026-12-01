import TruthMines.CirculantEvenCycles.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Circulant Graphs, Step-Bijection Colourings, and the Twisted-Torus Isomorphism

This module defines circulant graphs `circulantGraph`, `circulantFourZ`, and `circulantFour`,
proves their basic symmetries, regularity, and the isomorphism `C_5(1, 2) ≃g K_5`, establishes
the step-bijection local 4-tuple criterion for 3-ecd colourings (and its circulant and
twisted-torus specializations), and proves the graph isomorphism between a connected 4-regular
circulant `C_n(a, b)` and the twisted torus `twistedTorusGraph (n / gcd a n) (gcd a n) s`.
-/

set_option autoImplicit false

namespace TruthMines.CirculantEvenCycles

open SimpleGraph

/-! ### Circulant graphs -/

/-- The circulant graph on `ZMod n` with connection set `S`. -/
def circulantGraph (n : ℕ) (S : Finset (ZMod n)) : SimpleGraph (ZMod n) where
  Adj u v := u ≠ v ∧ (v - u ∈ S ∨ u - v ∈ S)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelCirculantGraph (n : ℕ) (S : Finset (ZMod n)) :
    DecidableRel (circulantGraph n S).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (v - u ∈ S ∨ u - v ∈ S)))

/-- The 4-regular-type circulant graph on `ZMod n` with generators `a, b : ZMod n`. -/
def circulantFourZ (n : ℕ) (a b : ZMod n) : SimpleGraph (ZMod n) :=
  circulantGraph n {a, b}

instance instDecidableRelCirculantFourZ (n : ℕ) (a b : ZMod n) :
    DecidableRel (circulantFourZ n a b).Adj :=
  instDecidableRelCirculantGraph n {a, b}

/-- The circulant graph `C_n(a, b)` on `ZMod n` with natural-number generators `a, b`. -/
def circulantFour (n a b : ℕ) : SimpleGraph (ZMod n) :=
  circulantFourZ n (a : ZMod n) (b : ZMod n)

instance instDecidableRelCirculantFour (n a b : ℕ) :
    DecidableRel (circulantFour n a b).Adj :=
  instDecidableRelCirculantFourZ n (a : ZMod n) (b : ZMod n)

/-! ### Symmetries and regularity of circulant graphs -/

theorem circulantFourZ_symm (n : ℕ) (a b : ZMod n) :
    circulantFourZ n a b = circulantFourZ n b a := by
  simp [circulantFourZ, Finset.pair_comm]

theorem circulantFour_symm (n a b : ℕ) :
    circulantFour n a b = circulantFour n b a :=
  circulantFourZ_symm n (a : ZMod n) (b : ZMod n)

theorem circulantFourZ_neg_right (n : ℕ) (a b : ZMod n) :
    circulantFourZ n a (-b) = circulantFourZ n a b := by
  ext u v
  simp only [circulantFourZ, circulantGraph, Finset.mem_insert, Finset.mem_singleton]
  have h1 : v - u = -b ↔ u - v = b := by
    constructor
    · intro h; calc u - v = -(v - u) := by ring
        _ = -(-b) := by rw [h]
        _ = b := by ring
    · intro h; calc v - u = -(u - v) := by ring
        _ = -b := by rw [h]
  have h2 : u - v = -b ↔ v - u = b := by
    constructor
    · intro h; calc v - u = -(u - v) := by ring
        _ = -(-b) := by rw [h]
        _ = b := by ring
    · intro h; calc u - v = -(v - u) := by ring
        _ = -b := by rw [h]
  tauto

theorem circulantFour_neg_right {n a b : ℕ} (hb : b ≤ n) :
    circulantFour n a (n - b) = circulantFour n a b := by
  unfold circulantFour
  have hcast : ((n - b : ℕ) : ZMod n) = -(b : ZMod n) := by
    rw [Nat.cast_sub hb, ZMod.natCast_self, zero_sub]
  rw [hcast]
  exact circulantFourZ_neg_right n (a : ZMod n) (b : ZMod n)

/-- Multiplying vertices by a unit `u : (ZMod n)ˣ` induces an isomorphism
`C_n(a, b) ≃g C_n(u * a, u * b)`. -/
def circulantFourZ_mul_unit {n : ℕ} (a b : ZMod n) (u : (ZMod n)ˣ) :
    circulantFourZ n a b ≃g circulantFourZ n (u * a) (u * b) where
  toEquiv :=
    { toFun := fun x => (u : ZMod n) * x
      invFun := fun x => ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x
      left_inv := fun x => by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul] }
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, circulantFourZ, circulantGraph,
      Finset.mem_insert, Finset.mem_singleton]
    have hmul_eq : ∀ p q : ZMod n, (u : ZMod n) * p = (u : ZMod n) * q ↔ p = q :=
      fun p q => Units.mul_right_inj u
    have hsub1 : (u : ZMod n) * y - (u : ZMod n) * x = (u : ZMod n) * (y - x) := by ring
    have hsub2 : (u : ZMod n) * x - (u : ZMod n) * y = (u : ZMod n) * (x - y) := by ring
    simp only [ne_eq, hsub1, hsub2, hmul_eq]

theorem circulantGraph_regular {n : ℕ} [NeZero n] {S : Finset (ZMod n)}
    (h0 : (0 : ZMod n) ∉ S)
    (hdisj : Disjoint S (S.image (fun x => -x))) :
    ∀ v : ZMod n, ((circulantGraph n S).neighborFinset v).card = 2 * S.card := by
  intro v
  have hnb : (circulantGraph n S).neighborFinset v =
      S.image (fun x => v + x) ∪ S.image (fun x => v - x) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [circulantGraph]
    constructor
    · rintro ⟨_, h | h⟩
      · exact Or.inl ⟨w - v, h, by ring⟩
      · exact Or.inr ⟨v - w, h, by ring⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨?_, Or.inl (by ring_nf; exact hx)⟩
        intro heq
        have hx0 : x = 0 := by
          have := congrArg (fun z => z - v) heq
          simpa using this.symm
        exact h0 (hx0 ▸ hx)
      · refine ⟨?_, Or.inr (by ring_nf; exact hx)⟩
        intro heq
        have hx0 : x = 0 := by
          have := congrArg (fun z => v - z) heq
          simpa using this.symm
        exact h0 (hx0 ▸ hx)
  have hdisj' : Disjoint (S.image (fun x => v + x)) (S.image (fun x => v - x)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_image] at hw1 hw2
    rcases hw1 with ⟨x, hx, rfl⟩
    rcases hw2 with ⟨y, hy, heq⟩
    have hxy : -y = x := by
      have := congrArg (fun z => z - v) heq
      calc -y = v - y - v := by ring
        _ = v + x - v := this
        _ = x := by ring
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_image.mpr ⟨y, hy, hxy⟩)
  have hinj1 : Function.Injective (fun x : ZMod n => v + x) := add_right_injective v
  have hinj2 : Function.Injective (fun x : ZMod n => v - x) := by
    intro x y h
    have := congrArg (fun z => v - z) h
    simpa using this
  rw [hnb, Finset.card_union_of_disjoint hdisj',
    Finset.card_image_of_injective S hinj1, Finset.card_image_of_injective S hinj2]
  omega

theorem circulantFourZ_regular {n : ℕ} [NeZero n] {a b : ZMod n}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha2 : a ≠ -a) (hb2 : b ≠ -b)
    (hab : a ≠ b) (hab' : a ≠ -b) :
    ∀ v : ZMod n, ((circulantFourZ n a b).neighborFinset v).card = 4 := by
  intro v
  have h0 : (0 : ZMod n) ∉ ({a, b} : Finset (ZMod n)) := by
    simp [ha0.symm, hb0.symm]
  have hdisj : Disjoint ({a, b} : Finset (ZMod n)) (({a, b} : Finset (ZMod n)).image (fun x => -x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with ⟨y, rfl | rfl, hy⟩
    · exact ha2 hy.symm
    · exact hab' hy.symm
    · exact hab' (by rw [← hy, neg_neg])
    · exact hb2 hy.symm
  have hreg := circulantGraph_regular h0 hdisj v
  rw [Finset.card_pair hab] at hreg
  exact hreg

private lemma natCast_ne_zero_of_lt {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkn, ZMod.val_zero] at hval
  omega

private lemma natCast_ne_neg_of_add_lt {n j k : ℕ} [NeZero n]
    (hpos : 0 < j + k) (hlt : j + k < n) :
    (j : ZMod n) ≠ -(k : ZMod n) := by
  intro h
  have hsum : ((j + k : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add, h, neg_add_cancel]
  exact natCast_ne_zero_of_lt hpos hlt hsum

theorem circulantFour_regular {n a b : ℕ} [NeZero n]
    (ha : 0 < a) (hab : a < b) (hb : 2 * b < n) :
    ∀ v : ZMod n, ((circulantFour n a b).neighborFinset v).card = 4 := by
  have han : a < n := by omega
  have hbn : b < n := by omega
  refine circulantFourZ_regular
    (natCast_ne_zero_of_lt ha han)
    (natCast_ne_zero_of_lt (by omega) hbn)
    (natCast_ne_neg_of_add_lt (by omega) (by omega))
    (natCast_ne_neg_of_add_lt (by omega) (by omega))
    ?_
    (natCast_ne_neg_of_add_lt (by omega) (by omega))
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt han, Nat.mod_eq_of_lt hbn] at hval
  omega

/-- `C_5(1, 2)` is isomorphic to the complete graph `K_5`. -/
def circulantFour_five_iso_top : circulantFour 5 1 2 ≃g (⊤ : SimpleGraph (Fin 5)) where
  toEquiv := Equiv.refl (Fin 5)
  map_rel_iff' := by
    intro a b
    have hiff : ∀ x y : ZMod 5,
        (x ≠ y) ↔ (x ≠ y ∧ (y - x ∈ ({(1 : ZMod 5), (2 : ZMod 5)} : Finset (ZMod 5)) ∨
                            x - y ∈ ({(1 : ZMod 5), (2 : ZMod 5)} : Finset (ZMod 5)))) := by
      decide
    exact hiff a b

theorem circulantFour_five_not_hasEcd : ¬ HasEcd (circulantFour 5 1 2) :=
  fun h => k5_not_hasEcd (hasEcd_of_iso circulantFour_five_iso_top h)

theorem circulantFour_five_ecdIndex_eq_top : ecdIndex (circulantFour 5 1 2) = ⊤ :=
  ecdIndex_eq_top_of_not_hasEcd circulantFour_five_not_hasEcd

/-! ### Step-bijection local 4-tuple criterion -/

/-- A 4-tuple of colours in `Fin 6` is valid for a 3-ecd colouring at a degree-4 vertex if
all four colours are distinct and every colour class `i ∈ {0, 1, 2}` that appears at all
appears with both `2 * i` and `2 * i + 1`. -/
def ValidFourTuple (c₁ c₂ c₃ c₄ : Fin 6) : Prop :=
  (c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₁ ≠ c₄ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₄ ∧ c₃ ≠ c₄) ∧
  ∀ i : Fin 3,
    (c₁.val / 2 = i.val ∨ c₂.val / 2 = i.val ∨ c₃.val / 2 = i.val ∨ c₄.val / 2 = i.val) →
    (c₁.val = 2 * i.val ∨ c₂.val = 2 * i.val ∨ c₃.val = 2 * i.val ∨ c₄.val = 2 * i.val) ∧
    (c₁.val = 2 * i.val + 1 ∨ c₂.val = 2 * i.val + 1 ∨ c₃.val = 2 * i.val + 1 ∨ c₄.val = 2 * i.val + 1)

theorem validFourTuple_of_even_odd {c₁ c₂ c₃ c₄ : Fin 6}
    (h1 : c₁.val % 2 = 0) (h2 : c₂.val % 2 = 0)
    (h3 : c₃.val % 2 = 1) (h4 : c₄.val % 2 = 1)
    (h12 : c₁ ≠ c₂)
    (hpair : (c₁.val / 2 = c₃.val / 2 ∧ c₂.val / 2 = c₄.val / 2) ∨
             (c₁.val / 2 = c₄.val / 2 ∧ c₂.val / 2 = c₃.val / 2)) :
    ValidFourTuple c₁ c₂ c₃ c₄ := by
  have h12val : c₁.val ≠ c₂.val := fun h => h12 (Fin.ext h)
  refine ⟨⟨h12, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h; exact absurd (congrArg Fin.val h) (by omega)
  · intro h; exact absurd (congrArg Fin.val h) (by omega)
  · intro h; exact absurd (congrArg Fin.val h) (by omega)
  · intro h; exact absurd (congrArg Fin.val h) (by omega)
  · intro h
    have hval := congrArg Fin.val h
    rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> omega
  · intro i hi
    rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · rcases hi with hi | hi | hi | hi
      · exact ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega)))⟩
      · exact ⟨Or.inr (Or.inl (by omega)), Or.inr (Or.inr (Or.inr (by omega)))⟩
      · exact ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega)))⟩
      · exact ⟨Or.inr (Or.inl (by omega)), Or.inr (Or.inr (Or.inr (by omega)))⟩
    · rcases hi with hi | hi | hi | hi
      · exact ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inr (by omega)))⟩
      · exact ⟨Or.inr (Or.inl (by omega)), Or.inr (Or.inr (Or.inl (by omega)))⟩
      · exact ⟨Or.inr (Or.inl (by omega)), Or.inr (Or.inr (Or.inl (by omega)))⟩
      · exact ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem exists_isKEcdColoring_three_of_stepBijs {V : Type*} [Fintype V]
    {G : SimpleGraph V}
    (step₁ step₂ : V ≃ V)
    (hadj : ∀ u v, G.Adj u v ↔
      v = step₁ u ∨ v = step₁.symm u ∨ v = step₂ u ∨ v = step₂.symm u)
    (hdist : ∀ v, step₁ v ≠ v ∧ step₂ v ≠ v ∧
      step₁ v ≠ step₁.symm v ∧ step₂ v ≠ step₂.symm v ∧
      step₁ v ≠ step₂ v ∧ step₁ v ≠ step₂.symm v ∧
      step₁.symm v ≠ step₂ v ∧ step₁.symm v ≠ step₂.symm v)
    (f₁ f₂ : V → Fin 6)
    (hvalid : ∀ v, ValidFourTuple
      (f₁ (step₁.symm v)) (f₁ v) (f₂ (step₂.symm v)) (f₂ v)) :
    ∃ F : Sym2 V → Fin 6, IsKEcdColoring G 3 F ∧
      ∀ v, v ∈ classSupport G F (⟨2, by omega⟩ : Fin 3) ↔
        (f₁ (step₁.symm v)).val ≥ 4 ∨ (f₁ v).val ≥ 4 ∨
        (f₂ (step₂.symm v)).val ≥ 4 ∨ (f₂ v).val ≥ 4 := by
  classical
  have hstep1_inj : ∀ u u', s(u, step₁ u) = s(u', step₁ u') → u = u' := by
    intro u u' h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨rfl, h2⟩
    · exact h1
    · exfalso
      have hsym : step₁ u' = step₁.symm u' := by
        have := congrArg step₁.symm h2
        simpa using this
      exact (hdist u').2.2.1 hsym
  have hstep2_inj : ∀ u u', s(u, step₂ u) = s(u', step₂ u') → u = u' := by
    intro u u' h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨rfl, h2⟩
    · exact h1
    · exfalso
      have hsym : step₂ u' = step₂.symm u' := by
        have := congrArg step₂.symm h2
        simpa using this
      exact (hdist u').2.2.2.1 hsym
  have hstep12_disj : ∀ u u', s(u, step₁ u) ≠ s(u', step₂ u') := by
    intro u u' h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact (hdist u).2.2.2.2.1 h2
    · have hsym : step₂ u' = step₁.symm u' := by
        have := congrArg step₁.symm h2
        simpa using this
      exact (hdist u').2.2.2.2.2.2.1 hsym.symm
  let F : Sym2 V → Fin 6 := fun e =>
    if h₁ : ∃ u, e = s(u, step₁ u) then f₁ h₁.choose
    else if h₂ : ∃ u, e = s(u, step₂ u) then f₂ h₂.choose
    else 0
  have hF1 : ∀ v, F s(v, step₁ v) = f₁ v := by
    intro v
    have hex : ∃ u, s(v, step₁ v) = s(u, step₁ u) := ⟨v, rfl⟩
    simp only [F, dif_pos hex]
    exact congrArg f₁ (hstep1_inj hex.choose v hex.choose_spec.symm)
  have hF1s : ∀ v, F s(v, step₁.symm v) = f₁ (step₁.symm v) := by
    intro v
    have hpair : s(v, step₁.symm v) = s(step₁.symm v, step₁ (step₁.symm v)) := by
      rw [step₁.apply_symm_apply, Sym2.eq_swap]
    rw [hpair]
    exact hF1 (step₁.symm v)
  have hF2 : ∀ v, F s(v, step₂ v) = f₂ v := by
    intro v
    have hnot1 : ¬ ∃ u, s(v, step₂ v) = s(u, step₁ u) := fun ⟨u, hu⟩ =>
      hstep12_disj u v hu.symm
    have hex : ∃ u, s(v, step₂ v) = s(u, step₂ u) := ⟨v, rfl⟩
    simp only [F, dif_neg hnot1, dif_pos hex]
    exact congrArg f₂ (hstep2_inj hex.choose v hex.choose_spec.symm)
  have hF2s : ∀ v, F s(v, step₂.symm v) = f₂ (step₂.symm v) := by
    intro v
    have hpair : s(v, step₂.symm v) = s(step₂.symm v, step₂ (step₂.symm v)) := by
      rw [step₂.apply_symm_apply, Sym2.eq_swap]
    rw [hpair]
    exact hF2 (step₂.symm v)
  refine ⟨F, ?_, ?_⟩
  · intro v i
    rcases hvalid v with ⟨⟨hd12, hd13, hd14, hd23, hd24, hd34⟩, hpair⟩
    have huniq_of_eq : ∀ t : ℕ,
        ((f₁ (step₁.symm v)).val = t ∨ (f₁ v).val = t ∨
         (f₂ (step₂.symm v)).val = t ∨ (f₂ v).val = t) →
        ∃! w, G.Adj v w ∧ (F s(v, w)).val = t := by
      intro t ht
      rcases ht with ht | ht | ht | ht
      · refine ⟨step₁.symm v, ⟨(hadj v _).mpr (Or.inr (Or.inl rfl)), by rw [hF1s, ht]⟩, ?_⟩
        intro w ⟨hvw, hfw⟩
        rcases (hadj v w).mp hvw with rfl | rfl | rfl | rfl
        · rw [hF1] at hfw; exact (hd12 (Fin.ext (ht.trans hfw.symm))).elim
        · rfl
        · rw [hF2] at hfw; exact (hd14 (Fin.ext (ht.trans hfw.symm))).elim
        · rw [hF2s] at hfw; exact (hd13 (Fin.ext (ht.trans hfw.symm))).elim
      · refine ⟨step₁ v, ⟨(hadj v _).mpr (Or.inl rfl), by rw [hF1, ht]⟩, ?_⟩
        intro w ⟨hvw, hfw⟩
        rcases (hadj v w).mp hvw with rfl | rfl | rfl | rfl
        · rfl
        · rw [hF1s] at hfw; exact (hd12 (Fin.ext (hfw.trans ht.symm))).elim
        · rw [hF2] at hfw; exact (hd24 (Fin.ext (ht.trans hfw.symm))).elim
        · rw [hF2s] at hfw; exact (hd23 (Fin.ext (ht.trans hfw.symm))).elim
      · refine ⟨step₂.symm v, ⟨(hadj v _).mpr (Or.inr (Or.inr (Or.inr rfl))), by rw [hF2s, ht]⟩, ?_⟩
        intro w ⟨hvw, hfw⟩
        rcases (hadj v w).mp hvw with rfl | rfl | rfl | rfl
        · rw [hF1] at hfw; exact (hd23 (Fin.ext (hfw.trans ht.symm))).elim
        · rw [hF1s] at hfw; exact (hd13 (Fin.ext (hfw.trans ht.symm))).elim
        · rw [hF2] at hfw; exact (hd34 (Fin.ext (ht.trans hfw.symm))).elim
        · rfl
      · refine ⟨step₂ v, ⟨(hadj v _).mpr (Or.inr (Or.inr (Or.inl rfl))), by rw [hF2, ht]⟩, ?_⟩
        intro w ⟨hvw, hfw⟩
        rcases (hadj v w).mp hvw with rfl | rfl | rfl | rfl
        · rw [hF1] at hfw; exact (hd24 (Fin.ext (hfw.trans ht.symm))).elim
        · rw [hF1s] at hfw; exact (hd14 (Fin.ext (hfw.trans ht.symm))).elim
        · rfl
        · rw [hF2s] at hfw; exact (hd34 (Fin.ext (hfw.trans ht.symm))).elim
    by_cases hcls :
        (f₁ (step₁.symm v)).val / 2 = i.val ∨ (f₁ v).val / 2 = i.val ∨
        (f₂ (step₂.symm v)).val / 2 = i.val ∨ (f₂ v).val / 2 = i.val
    · right
      rcases hpair i hcls with ⟨heven, hodd⟩
      exact ⟨huniq_of_eq (2 * i.val) heven, huniq_of_eq (2 * i.val + 1) hodd⟩
    · left
      push Not at hcls
      intro w hvw
      rcases (hadj v w).mp hvw with rfl | rfl | rfl | rfl
      · rw [hF1]; exact hcls.2.1
      · rw [hF1s]; exact hcls.1
      · rw [hF2]; exact hcls.2.2.2
      · rw [hF2s]; exact hcls.2.2.1
  · intro v
    simp only [classSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdiv2 : ∀ c : Fin 6, c.val / 2 = 2 ↔ c.val ≥ 4 := fun c => by
      have := c.isLt; omega
    constructor
    · rintro ⟨w, hvw, hcol⟩
      rcases (hadj v w).mp hvw with rfl | rfl | rfl | rfl
      · rw [hF1] at hcol; exact Or.inr (Or.inl ((hdiv2 _).mp hcol))
      · rw [hF1s] at hcol; exact Or.inl ((hdiv2 _).mp hcol)
      · rw [hF2] at hcol; exact Or.inr (Or.inr (Or.inr ((hdiv2 _).mp hcol)))
      · rw [hF2s] at hcol; exact Or.inr (Or.inr (Or.inl ((hdiv2 _).mp hcol)))
    · rintro (h | h | h | h)
      · exact ⟨step₁.symm v, (hadj v _).mpr (Or.inr (Or.inl rfl)),
          by rw [hF1s]; exact (hdiv2 _).mpr h⟩
      · exact ⟨step₁ v, (hadj v _).mpr (Or.inl rfl),
          by rw [hF1]; exact (hdiv2 _).mpr h⟩
      · exact ⟨step₂.symm v, (hadj v _).mpr (Or.inr (Or.inr (Or.inr rfl))),
          by rw [hF2s]; exact (hdiv2 _).mpr h⟩
      · exact ⟨step₂ v, (hadj v _).mpr (Or.inr (Or.inr (Or.inl rfl))),
          by rw [hF2]; exact (hdiv2 _).mpr h⟩

theorem exists_isKEcdColoring_three_circulantFour {n : ℕ} [NeZero n]
    {a b : ZMod n}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha2 : a ≠ -a) (hb2 : b ≠ -b)
    (hab : a ≠ b) (hab' : a ≠ -b)
    (f₁ f₂ : ZMod n → Fin 6)
    (hvalid : ∀ v : ZMod n, ValidFourTuple (f₁ (v - a)) (f₁ v) (f₂ (v - b)) (f₂ v)) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFourZ n a b) 3 F ∧
      ∀ v : ZMod n, v ∈ classSupport (circulantFourZ n a b) F (⟨2, by omega⟩ : Fin 3) ↔
        (f₁ (v - a)).val ≥ 4 ∨ (f₁ v).val ≥ 4 ∨
        (f₂ (v - b)).val ≥ 4 ∨ (f₂ v).val ≥ 4 := by
  let step₁ : ZMod n ≃ ZMod n := Equiv.addRight a
  let step₂ : ZMod n ≃ ZMod n := Equiv.addRight b
  have hstep1 : ∀ v : ZMod n, step₁ v = v + a := fun _ => rfl
  have hstep2 : ∀ v : ZMod n, step₂ v = v + b := fun _ => rfl
  have hsym1 : ∀ v : ZMod n, step₁.symm v = v - a := fun v => (sub_eq_add_neg v a).symm
  have hsym2 : ∀ v : ZMod n, step₂.symm v = v - b := fun v => (sub_eq_add_neg v b).symm
  have hadj : ∀ u v : ZMod n, (circulantFourZ n a b).Adj u v ↔
      v = step₁ u ∨ v = step₁.symm u ∨ v = step₂ u ∨ v = step₂.symm u := by
    intro u v
    simp only [circulantFourZ, circulantGraph, Finset.mem_insert, Finset.mem_singleton,
      hstep1, hstep2, hsym1, hsym2]
    constructor
    · rintro ⟨_, (h | h) | (h | h)⟩
      · exact Or.inl (by calc v = u + (v - u) := by ring
          _ = u + a := by rw [h])
      · exact Or.inr (Or.inr (Or.inl (by calc v = u + (v - u) := by ring
          _ = u + b := by rw [h])))
      · exact Or.inr (Or.inl (by calc v = u - (u - v) := by ring
          _ = u - a := by rw [h]))
      · exact Or.inr (Or.inr (Or.inr (by calc v = u - (u - v) := by ring
          _ = u - b := by rw [h])))
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨fun h => ha0 ?_, Or.inl (Or.inl (by ring))⟩
        calc a = (u + a) - u := by ring
          _ = u - u := by rw [← h]
          _ = 0 := by ring
      · refine ⟨fun h => ha0 ?_, Or.inr (Or.inl (by ring))⟩
        calc a = u - (u - a) := by ring
          _ = u - u := by rw [← h]
          _ = 0 := by ring
      · refine ⟨fun h => hb0 ?_, Or.inl (Or.inr (by ring))⟩
        calc b = (u + b) - u := by ring
          _ = u - u := by rw [← h]
          _ = 0 := by ring
      · refine ⟨fun h => hb0 ?_, Or.inr (Or.inr (by ring))⟩
        calc b = u - (u - b) := by ring
          _ = u - u := by rw [← h]
          _ = 0 := by ring
  have hdist : ∀ v : ZMod n, step₁ v ≠ v ∧ step₂ v ≠ v ∧
      step₁ v ≠ step₁.symm v ∧ step₂ v ≠ step₂.symm v ∧
      step₁ v ≠ step₂ v ∧ step₁ v ≠ step₂.symm v ∧
      step₁.symm v ≠ step₂ v ∧ step₁.symm v ≠ step₂.symm v := by
    intro v
    simp only [hstep1, hstep2, hsym1, hsym2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact ha0 (by calc a = (v + a) - v := by ring
        _ = v - v := by rw [h]
        _ = 0 := by ring)
    · intro h; exact hb0 (by calc b = (v + b) - v := by ring
        _ = v - v := by rw [h]
        _ = 0 := by ring)
    · intro h; exact ha2 (by calc a = (v + a) - v := by ring
        _ = (v - a) - v := by rw [h]
        _ = -a := by ring)
    · intro h; exact hb2 (by calc b = (v + b) - v := by ring
        _ = (v - b) - v := by rw [h]
        _ = -b := by ring)
    · intro h; exact hab (by calc a = (v + a) - v := by ring
        _ = (v + b) - v := by rw [h]
        _ = b := by ring)
    · intro h; exact hab' (by calc a = (v + a) - v := by ring
        _ = (v - b) - v := by rw [h]
        _ = -b := by ring)
    · intro h; exact hab' (by calc a = v - (v - a) := by ring
        _ = v - (v + b) := by rw [h]
        _ = -b := by ring)
    · intro h; exact hab (by calc a = v - (v - a) := by ring
        _ = v - (v - b) := by rw [h]
        _ = b := by ring)
  have hvalid' : ∀ v : ZMod n,
      ValidFourTuple (f₁ (step₁.symm v)) (f₁ v) (f₂ (step₂.symm v)) (f₂ v) := by
    intro v
    rw [hsym1, hsym2]
    exact hvalid v
  rcases exists_isKEcdColoring_three_of_stepBijs step₁ step₂ hadj hdist f₁ f₂ hvalid' with
    ⟨F, hcol, hsupp⟩
  refine ⟨F, hcol, fun v => ?_⟩
  simpa only [hsym1, hsym2] using hsupp v

private lemma zmod_sub_natCast_val {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n)
    (v : ZMod n) : (v - (k : ZMod n)).val = (v.val + n - k) % n := by
  have hneg : -(k : ZMod n) = ((n - k : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (le_of_lt hkn), ZMod.natCast_self, zero_sub]
  rw [sub_eq_add_neg, hneg, ZMod.val_add, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : n - k < n), Nat.add_sub_assoc (le_of_lt hkn)]

theorem exists_isKEcdColoring_three_circulantOneS {n S : ℕ} [NeZero n]
    (hS : 2 ≤ S) (h2S : 2 * S < n)
    (f₁ fS : Fin n → Fin 6)
    (hvalid : ∀ v : Fin n,
      ValidFourTuple
        (f₁ ⟨(v.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (f₁ v)
        (fS ⟨(v.val + n - S) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (fS v)) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      ∀ v : ZMod n, v ∈ classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3) ↔
        (f₁ ⟨(v.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩).val ≥ 4 ∨
        (f₁ ⟨v.val, v.val_lt⟩).val ≥ 4 ∨
        (fS ⟨(v.val + n - S) % n, Nat.mod_lt _ (NeZero.pos n)⟩).val ≥ 4 ∨
        (fS ⟨v.val, v.val_lt⟩).val ≥ 4 := by
  have h1n : 1 < n := by omega
  have hSn : S < n := by omega
  have ha0 : ((1 : ℕ) : ZMod n) ≠ 0 := natCast_ne_zero_of_lt (by omega) h1n
  have hb0 : (S : ZMod n) ≠ 0 := natCast_ne_zero_of_lt (by omega) hSn
  have ha2 : ((1 : ℕ) : ZMod n) ≠ -((1 : ℕ) : ZMod n) :=
    natCast_ne_neg_of_add_lt (by omega) (by omega)
  have hb2 : (S : ZMod n) ≠ -(S : ZMod n) :=
    natCast_ne_neg_of_add_lt (by omega) (by omega)
  have hab : ((1 : ℕ) : ZMod n) ≠ (S : ZMod n) := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt hSn] at hval
    omega
  have hab' : ((1 : ℕ) : ZMod n) ≠ -(S : ZMod n) :=
    natCast_ne_neg_of_add_lt (by omega) (by omega)
  let g₁ : ZMod n → Fin 6 := fun v => f₁ ⟨v.val, v.val_lt⟩
  let gS : ZMod n → Fin 6 := fun v => fS ⟨v.val, v.val_lt⟩
  have hsub1 : ∀ v : ZMod n,
      (⟨(v - ((1 : ℕ) : ZMod n)).val, ZMod.val_lt _⟩ : Fin n) =
      ⟨(v.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := fun v =>
    Fin.ext (zmod_sub_natCast_val (by omega) h1n v)
  have hsubS : ∀ v : ZMod n,
      (⟨(v - (S : ZMod n)).val, ZMod.val_lt _⟩ : Fin n) =
      ⟨(v.val + n - S) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := fun v =>
    Fin.ext (zmod_sub_natCast_val (by omega) hSn v)
  have hvalidZ : ∀ v : ZMod n,
      ValidFourTuple (g₁ (v - ((1 : ℕ) : ZMod n))) (g₁ v) (gS (v - (S : ZMod n))) (gS v) := by
    intro v
    dsimp only [g₁, gS]
    rw [hsub1 v, hsubS v]
    exact hvalid ⟨v.val, v.val_lt⟩
  rcases exists_isKEcdColoring_three_circulantFour ha0 hb0 ha2 hb2 hab hab' g₁ gS hvalidZ with
    ⟨F, hcol, hsupp⟩
  refine ⟨F, hcol, fun v => ?_⟩
  have hv := hsupp v
  dsimp only [g₁, gS] at hv
  rw [hsub1 v, hsubS v] at hv
  exact hv

/-! ### Twisted torus graph and isomorphism -/

/-- Horizontal +1 shift on the twisted torus `Fin L × Fin d`. -/
def horizStep (L d : ℕ) [NeZero L] : (Fin L × Fin d) ≃ (Fin L × Fin d) where
  toFun p := (⟨(p.1.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩, p.2)
  invFun p := (⟨(p.1.val + (L - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩, p.2)
  left_inv := by
    rintro ⟨⟨x, hx⟩, y⟩
    have hL : 0 < L := NeZero.pos L
    dsimp only
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp only
    rw [Nat.mod_add_mod, show x + 1 + (L - 1) = x + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  right_inv := by
    rintro ⟨⟨x, hx⟩, y⟩
    have hL : 0 < L := NeZero.pos L
    dsimp only
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp only
    rw [Nat.mod_add_mod, show x + (L - 1) + 1 = x + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hx]

@[simp]
lemma horizStep_apply (L d : ℕ) [NeZero L] (p : Fin L × Fin d) :
    horizStep L d p = (⟨(p.1.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩, p.2) :=
  rfl

@[simp]
lemma horizStep_symm_apply (L d : ℕ) [NeZero L] (p : Fin L × Fin d) :
    (horizStep L d).symm p = (⟨(p.1.val + (L - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩, p.2) :=
  rfl

/-- Vertical +1 shift with horizontal twist `s` on wrapping `y = d - 1 → 0`. -/
def vertStep (L d s : ℕ) [NeZero L] [NeZero d] : (Fin L × Fin d) ≃ (Fin L × Fin d) where
  toFun p :=
    if h : p.2.val + 1 < d then
      (p.1, ⟨p.2.val + 1, h⟩)
    else
      (⟨(p.1.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩, ⟨0, NeZero.pos d⟩)
  invFun p :=
    if h : 0 < p.2.val then
      (p.1, ⟨p.2.val - 1, by omega⟩)
    else
      (⟨(p.1.val + (L - s % L)) % L, Nat.mod_lt _ (NeZero.pos L)⟩,
        ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩)
  left_inv := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hL : 0 < L := NeZero.pos L
    have hd : 0 < d := NeZero.pos d
    dsimp only
    by_cases h1 : y + 1 < d
    · rw [dif_pos h1]
      dsimp only
      rw [dif_pos (by omega : 0 < y + 1)]
      refine Prod.ext rfl (Fin.ext ?_)
      dsimp only
      omega
    · rw [dif_neg h1]
      dsimp only
      rw [dif_neg (by omega : ¬ (0 < 0))]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · dsimp only
        have hsL : s % L < L := Nat.mod_lt s hL
        calc ((x + s) % L + (L - s % L)) % L
            = (x + s + (L - s % L)) % L := Nat.mod_add_mod _ _ _
          _ = ((x + s) % L + (L - s % L) % L) % L := Nat.add_mod _ _ _
          _ = ((x + s % L) % L + (L - s % L) % L) % L := by
              rw [Nat.add_mod x s L, Nat.add_mod x (s % L) L, Nat.mod_mod]
          _ = (x + s % L + (L - s % L)) % L := (Nat.add_mod _ _ _).symm
          _ = (x + L) % L := by rw [show x + s % L + (L - s % L) = x + L by omega]
          _ = x := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · dsimp only
        omega
  right_inv := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hL : 0 < L := NeZero.pos L
    have hd : 0 < d := NeZero.pos d
    dsimp only
    by_cases h1 : 0 < y
    · rw [dif_pos h1]
      dsimp only
      rw [dif_pos (by omega : y - 1 + 1 < d)]
      refine Prod.ext rfl (Fin.ext ?_)
      dsimp only
      omega
    · rw [dif_neg h1]
      dsimp only
      rw [dif_neg (by omega : ¬ (d - 1 + 1 < d))]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · dsimp only
        have hsL : s % L < L := Nat.mod_lt s hL
        calc ((x + (L - s % L)) % L + s) % L
            = (x + (L - s % L) + s) % L := Nat.mod_add_mod _ _ _
          _ = ((x + (L - s % L)) % L + s % L) % L := Nat.add_mod _ _ _
          _ = (x + (L - s % L) + s % L) % L := by
              rw [Nat.mod_add_mod]
          _ = (x + L) % L := by rw [show x + (L - s % L) + s % L = x + L by omega]
          _ = x := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · dsimp only
        omega

@[simp]
lemma vertStep_apply (L d s : ℕ) [NeZero L] [NeZero d] (p : Fin L × Fin d) :
    vertStep L d s p =
      if h : p.2.val + 1 < d then
        (p.1, ⟨p.2.val + 1, h⟩)
      else
        (⟨(p.1.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩, ⟨0, NeZero.pos d⟩) :=
  rfl

@[simp]
lemma vertStep_symm_apply (L d s : ℕ) [NeZero L] [NeZero d] (p : Fin L × Fin d) :
    (vertStep L d s).symm p =
      if h : 0 < p.2.val then
        (p.1, ⟨p.2.val - 1, by omega⟩)
      else
        (⟨(p.1.val + (L - s % L)) % L, Nat.mod_lt _ (NeZero.pos L)⟩,
          ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) :=
  rfl

/-- The twisted torus graph `T(L, d, s)` on `Fin L × Fin d`, with edges generated by
`horizStep L d` and `vertStep L d s`. -/
def twistedTorusGraph (L d s : ℕ) [NeZero L] [NeZero d] :
    SimpleGraph (Fin L × Fin d) where
  Adj p q := p ≠ q ∧
    (q = horizStep L d p ∨ q = (horizStep L d).symm p ∨
     q = vertStep L d s p ∨ q = (vertStep L d s).symm p)
  symm := ⟨fun p q ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (Equiv.symm_apply_apply _ _).symm)
    · exact Or.inl (Equiv.apply_symm_apply _ _).symm
    · exact Or.inr (Or.inr (Or.inr (Equiv.symm_apply_apply _ _).symm))
    · exact Or.inr (Or.inr (Or.inl (Equiv.apply_symm_apply _ _).symm))⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem exists_isKEcdColoring_three_twistedTorus {L d s : ℕ} [NeZero L] [NeZero d]
    (hL : 3 ≤ L) (hd : 3 ≤ d) (_hs : s < L)
    (fH fV : Fin L × Fin d → Fin 6)
    (hvalid : ∀ p, ValidFourTuple
      (fH ((horizStep L d).symm p)) (fH p)
      (fV ((vertStep L d s).symm p)) (fV p)) :
    ∃ F, IsKEcdColoring (twistedTorusGraph L d s) 3 F := by
  have hdist : ∀ p : Fin L × Fin d,
      horizStep L d p ≠ p ∧ vertStep L d s p ≠ p ∧
      horizStep L d p ≠ (horizStep L d).symm p ∧
      vertStep L d s p ≠ (vertStep L d s).symm p ∧
      horizStep L d p ≠ vertStep L d s p ∧
      horizStep L d p ≠ (vertStep L d s).symm p ∧
      (horizStep L d).symm p ≠ vertStep L d s p ∧
      (horizStep L d).symm p ≠ (vertStep L d s).symm p := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hv_snd_ne : (vertStep L d s (⟨x, hx⟩, ⟨y, hy⟩)).2.val ≠ y := by
      simp only [vertStep_apply]
      split_ifs <;> dsimp only <;> omega
    have hvs_snd_ne : ((vertStep L d s).symm (⟨x, hx⟩, ⟨y, hy⟩)).2.val ≠ y := by
      simp only [vertStep_symm_apply]
      split_ifs <;> dsimp only <;> omega
    have hmod_plus : (x + 1) % L = if x + 1 < L then x + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show x + 1 = L by omega, Nat.mod_self]
    have hmod_minus : (x + (L - 1)) % L = if x = 0 then L - 1 else x - 1 := by
      split_ifs with hz
      · subst hz; simp only [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · rw [show x + (L - 1) = (x - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p => p.1.val) h
      simp only [horizStep_apply] at h1
      rw [hmod_plus] at h1
      split_ifs at h1 <;> omega
    · intro h
      exact hv_snd_ne (congrArg (fun p => p.2.val) h)
    · intro h
      have h1 := congrArg (fun p => p.1.val) h
      simp only [horizStep_apply, horizStep_symm_apply] at h1
      rw [hmod_plus, hmod_minus] at h1
      split_ifs at h1 <;> omega
    · intro h
      have h2 := congrArg (fun p => p.2.val) h
      simp only [vertStep_apply, vertStep_symm_apply] at h2
      split_ifs at h2 <;> dsimp only at h2 <;> omega
    · intro h
      have h2 := congrArg (fun p => p.2.val) h
      simp only [horizStep_apply] at h2
      exact hv_snd_ne h2.symm
    · intro h
      have h2 := congrArg (fun p => p.2.val) h
      simp only [horizStep_apply] at h2
      exact hvs_snd_ne h2.symm
    · intro h
      have h2 := congrArg (fun p => p.2.val) h
      simp only [horizStep_symm_apply] at h2
      exact hv_snd_ne h2.symm
    · intro h
      have h2 := congrArg (fun p => p.2.val) h
      simp only [horizStep_symm_apply] at h2
      exact hvs_snd_ne h2.symm
  have hadj : ∀ p q : Fin L × Fin d, (twistedTorusGraph L d s).Adj p q ↔
      q = horizStep L d p ∨ q = (horizStep L d).symm p ∨
      q = vertStep L d s p ∨ q = (vertStep L d s).symm p := by
    intro p q
    simp only [twistedTorusGraph]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    intro heq
    subst heq
    rcases h with h | h | h | h
    · exact (hdist p).1 h.symm
    · exact (hdist p).1 ((congrArg (horizStep L d) h).trans (Equiv.apply_symm_apply _ _))
    · exact (hdist p).2.1 h.symm
    · exact (hdist p).2.1 ((congrArg (vertStep L d s) h).trans (Equiv.apply_symm_apply _ _))
  exact (exists_isKEcdColoring_three_of_stepBijs (horizStep L d) (vertStep L d s)
    hadj hdist fH fV hvalid).imp fun _ h => h.1

private lemma coprime_of_gcd_gcd_eq_one {n a b : ℕ}
    (hconn : Nat.gcd n (Nat.gcd a b) = 1) :
    Nat.Coprime b (Nat.gcd a n) := by
  rw [Nat.Coprime]
  have hdvd : Nat.gcd b (Nat.gcd a n) ∣ Nat.gcd n (Nat.gcd a b) := by
    refine Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _))
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  rw [hconn] at hdvd
  exact Nat.dvd_one.mp hdvd

theorem exists_twist_param {n a b : ℕ}
    (_hodd : Odd n) (ha0 : 0 < a) (han : a < n) (_hb0 : 0 < b) (_hbn : b < n)
    (hconn : Nat.gcd n (Nat.gcd a b) = 1) :
    ∃ s < n / Nat.gcd a n,
      (Nat.gcd a n * b) % n = (s * a) % n ∧
      Nat.gcd s (n / Nat.gcd a n) = Nat.gcd b n := by
  set d := Nat.gcd a n
  set L := n / d
  set a₀ := a / d
  have hn0 : 0 < n := lt_trans ha0 han
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n ha0
  have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a n
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right a n
  have hda₀ : d * a₀ = a := Nat.mul_div_cancel' hd_dvd_a
  have hdL : d * L = n := Nat.mul_div_cancel' hd_dvd_n
  have hL_ne : L ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdL
    omega
  have : NeZero L := ⟨hL_ne⟩
  have hcop_a0L : Nat.Coprime a₀ L := Nat.coprime_div_gcd_div_gcd hd_pos
  have hcop_bd : Nat.Coprime b d := coprime_of_gcd_gcd_eq_one hconn
  let u : (ZMod L)ˣ := ZMod.unitOfCoprime a₀ hcop_a0L
  let s : ℕ := ((b : ZMod L) * ((u⁻¹ : (ZMod L)ˣ) : ZMod L)).val
  have hs_lt : s < L := ZMod.val_lt _
  have hs_mul_zmod : (s : ZMod L) * (a₀ : ZMod L) = (b : ZMod L) := by
    have hs_cast : (s : ZMod L) = (b : ZMod L) * ((u⁻¹ : (ZMod L)ˣ) : ZMod L) :=
      ZMod.natCast_zmod_val _
    have hu_cast : ((u : (ZMod L)ˣ) : ZMod L) = (a₀ : ZMod L) :=
      ZMod.coe_unitOfCoprime a₀ hcop_a0L
    rw [hs_cast, ← hu_cast, mul_assoc, Units.inv_mul, mul_one]
  have hs_mod : (s * a₀) % L = b % L := by
    have hval := congrArg ZMod.val hs_mul_zmod
    rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast] at hval
    exact hval
  have htwist : (d * b) % n = (s * a) % n := by
    calc (d * b) % n
        = (d * b) % (d * L) := by rw [hdL]
      _ = d * (b % L) := Nat.mul_mod_mul_left d b L
      _ = d * ((s * a₀) % L) := by rw [hs_mod]
      _ = (d * (s * a₀)) % (d * L) := (Nat.mul_mod_mul_left d (s * a₀) L).symm
      _ = (s * a) % n := by
          rw [hdL, show d * (s * a₀) = s * (d * a₀) by ring, hda₀]
  have hgcd_bn : Nat.gcd b n = Nat.gcd b L := by
    rw [← hdL, Nat.gcd_comm, hcop_bd.symm.gcd_mul_left_cancel L, Nat.gcd_comm]
  have hgcd_sL : Nat.gcd s L = Nat.gcd b n := by
    rw [hgcd_bn]
    have h1 : Nat.gcd (s * a₀) L = Nat.gcd s L :=
      hcop_a0L.gcd_mul_right_cancel s
    have h2 : Nat.gcd (s * a₀) L = Nat.gcd ((s * a₀) % L) L := by
      rw [Nat.gcd_comm (s * a₀) L, Nat.gcd_rec]
    have h3 : Nat.gcd b L = Nat.gcd (b % L) L := by
      rw [Nat.gcd_comm b L, Nat.gcd_rec]
    rw [← h1, h2, hs_mod, ← h3]
  exact ⟨s, hs_lt, htwist, hgcd_sL⟩

/-- Graph isomorphism between a connected 4-regular circulant `C_n(a, b)` and the twisted
torus `twistedTorusGraph (n / gcd a n) (gcd a n) s` when `(gcd a n * b) % n = (s * a) % n`. -/
noncomputable def circulantFourEquivTwistedTorus {n a b s : ℕ}
    [NeZero n] [NeZero (n / Nat.gcd a n)] [NeZero (Nat.gcd a n)]
    (_hodd : Odd n) (ha0 : 0 < a) (_han : a < n) (_hb0 : 0 < b) (_hbn : b < n)
    (_hab : (a : ZMod n) ≠ (b : ZMod n)) (_hab' : (a : ZMod n) ≠ -(b : ZMod n))
    (hconn : Nat.gcd n (Nat.gcd a b) = 1)
    (_hd : 3 ≤ Nat.gcd a n) (_hL : 3 ≤ n / Nat.gcd a n)
    (_hs : s < n / Nat.gcd a n) (htwist : (Nat.gcd a n * b) % n = (s * a) % n) :
    circulantFour n a b ≃g twistedTorusGraph (n / Nat.gcd a n) (Nat.gcd a n) s := by
  let d := Nat.gcd a n
  let L := n / d
  let a₀ := a / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n ha0
  have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a n
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right a n
  have hda₀ : d * a₀ = a := Nat.mul_div_cancel' hd_dvd_a
  have hdL : d * L = n := Nat.mul_div_cancel' hd_dvd_n
  have hcop_a0L : Nat.Coprime a₀ L := Nat.coprime_div_gcd_div_gcd hd_pos
  have hcop_bd : Nat.Coprime b d := coprime_of_gcd_gcd_eq_one hconn
  let φ : Fin L × Fin d → ZMod n := fun p =>
    (p.1.val : ZMod n) * (a : ZMod n) + (p.2.val : ZMod n) * (b : ZMod n)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ hEq
    dsimp only [φ] at hEq
    -- First deduce `y₁ = y₂` by reducing modulo `d`.
    have hy_eq : y₁ = y₂ := by
      let red : ZMod n →+* ZMod d := ZMod.castHom hd_dvd_n (ZMod d)
      have hred := congrArg red hEq
      simp only [map_add, map_mul, map_natCast] at hred
      have ha_zero : (a : ZMod d) = 0 := by
        rw [← hda₀, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [ha_zero, mul_zero, mul_zero, zero_add, zero_add] at hred
      let ub : (ZMod d)ˣ := ZMod.unitOfCoprime b hcop_bd
      have hub : ((ub : (ZMod d)ˣ) : ZMod d) = (b : ZMod d) :=
        ZMod.coe_unitOfCoprime b hcop_bd
      rw [← hub] at hred
      have hy_zmod : (y₁ : ZMod d) = (y₂ : ZMod d) := Units.mul_left_inj ub |>.mp hred
      have hy_val := congrArg ZMod.val hy_zmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy₁, Nat.mod_eq_of_lt hy₂] at hy_val
      exact hy_val
    subst hy_eq
    -- Next deduce `x₁ = x₂` by cancelling `d` and inverting `a₀` modulo `L`.
    have hx_eq : x₁ = x₂ := by
      have hxa : ((x₁ * a : ℕ) : ZMod n) = ((x₂ * a : ℕ) : ZMod n) := by
        push_cast
        exact add_right_cancel hEq
      have hxa_val := congrArg ZMod.val hxa
      rw [ZMod.val_natCast, ZMod.val_natCast] at hxa_val
      have hmul_eq : d * ((x₁ * a₀) % L) = d * ((x₂ * a₀) % L) := by
        calc d * ((x₁ * a₀) % L)
            = (d * (x₁ * a₀)) % (d * L) := (Nat.mul_mod_mul_left d (x₁ * a₀) L).symm
          _ = (x₁ * a) % n := by rw [hdL, show d * (x₁ * a₀) = x₁ * (d * a₀) by ring, hda₀]
          _ = (x₂ * a) % n := hxa_val
          _ = (d * (x₂ * a₀)) % (d * L) := by
              rw [hdL, show d * (x₂ * a₀) = x₂ * (d * a₀) by ring, hda₀]
          _ = d * ((x₂ * a₀) % L) := Nat.mul_mod_mul_left d (x₂ * a₀) L
      have hmodL : (x₁ * a₀) % L = (x₂ * a₀) % L := Nat.eq_of_mul_eq_mul_left hd_pos hmul_eq
      have hxz : (x₁ : ZMod L) * (a₀ : ZMod L) = (x₂ : ZMod L) * (a₀ : ZMod L) := by
        have h1 : ((x₁ * a₀ : ℕ) : ZMod L) = (((x₁ * a₀) % L : ℕ) : ZMod L) := by
          rw [ZMod.natCast_mod]
        have h2 : ((x₂ * a₀ : ℕ) : ZMod L) = (((x₂ * a₀) % L : ℕ) : ZMod L) := by
          rw [ZMod.natCast_mod]
        have h3 : ((x₁ * a₀ : ℕ) : ZMod L) = ((x₂ * a₀ : ℕ) : ZMod L) := by
          rw [h1, h2, hmodL]
        simpa [Nat.cast_mul] using h3
      let ua : (ZMod L)ˣ := ZMod.unitOfCoprime a₀ hcop_a0L
      have hua : ((ua : (ZMod L)ˣ) : ZMod L) = (a₀ : ZMod L) :=
        ZMod.coe_unitOfCoprime a₀ hcop_a0L
      rw [← hua] at hxz
      have hx_zmod : (x₁ : ZMod L) = (x₂ : ZMod L) := Units.mul_left_inj ua |>.mp hxz
      have hx_val := congrArg ZMod.val hx_zmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂] at hx_val
      exact hx_val
    subst hx_eq
    rfl
  have hcard : Fintype.card (Fin L × Fin d) = Fintype.card (ZMod n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, mul_comm, hdL]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩
  let e : Fin L × Fin d ≃ ZMod n := Equiv.ofBijective φ hφ_bij
  have hLa : (L : ZMod n) * (a : ZMod n) = 0 := by
    calc (L : ZMod n) * (a : ZMod n)
        = ((L * a : ℕ) : ZMod n) := by rw [Nat.cast_mul]
      _ = ((n * a₀ : ℕ) : ZMod n) := by
          rw [← hda₀, show L * (d * a₀) = (d * L) * a₀ by ring, hdL]
      _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hmodL_a : ∀ m : ℕ, ((m % L : ℕ) : ZMod n) * (a : ZMod n) = (m : ZMod n) * (a : ZMod n) := by
    intro m
    have hdiv : L * (m / L) + m % L = m := Nat.div_add_mod m L
    calc ((m % L : ℕ) : ZMod n) * (a : ZMod n)
        = ((L * (m / L) + m % L : ℕ) : ZMod n) * (a : ZMod n) := by
          push_cast
          calc ((m % L : ℕ) : ZMod n) * (a : ZMod n)
              = ((L : ZMod n) * (a : ZMod n)) * ((m / L : ℕ) : ZMod n) +
                ((m % L : ℕ) : ZMod n) * (a : ZMod n) := by rw [hLa, zero_mul, zero_add]
            _ = _ := by ring
      _ = (m : ZMod n) * (a : ZMod n) := by rw [hdiv]
  have htwist_zmod : (s : ZMod n) * (a : ZMod n) = (d : ZMod n) * (b : ZMod n) := by
    have h1 : ((d * b : ℕ) : ZMod n) = ((s * a : ℕ) : ZMod n) := by
      rw [← ZMod.natCast_mod, htwist, ZMod.natCast_mod]
    simpa [Nat.cast_mul] using h1.symm
  have hφ_horiz : ∀ p : Fin L × Fin d, φ (horizStep L d p) = φ p + (a : ZMod n) := by
    rintro ⟨x, y⟩
    dsimp only [φ, horizStep_apply]
    rw [hmodL_a (x.val + 1)]
    push_cast
    ring
  have hφ_vert : ∀ p : Fin L × Fin d, φ (vertStep L d s p) = φ p + (b : ZMod n) := by
    rintro ⟨x, y⟩
    dsimp only [φ, vertStep_apply]
    split_ifs with hy
    · dsimp only
      push_cast
      ring
    · dsimp only
      have hyd : y.val + 1 = d := by omega
      rw [hmodL_a (x.val + s), Nat.cast_zero, zero_mul, add_zero]
      push_cast
      calc ((x.val : ZMod n) + (s : ZMod n)) * (a : ZMod n)
          = (x.val : ZMod n) * (a : ZMod n) + (s : ZMod n) * (a : ZMod n) := by ring
        _ = (x.val : ZMod n) * (a : ZMod n) + (d : ZMod n) * (b : ZMod n) := by rw [htwist_zmod]
        _ = (x.val : ZMod n) * (a : ZMod n) + ((y.val + 1 : ℕ) : ZMod n) * (b : ZMod n) := by
            rw [hyd]
        _ = (x.val : ZMod n) * (a : ZMod n) + (y.val : ZMod n) * (b : ZMod n) + (b : ZMod n) := by
            push_cast; ring
  have hφ_horiz_symm : ∀ p : Fin L × Fin d, φ ((horizStep L d).symm p) = φ p - (a : ZMod n) := by
    intro p
    have h := hφ_horiz ((horizStep L d).symm p)
    rw [(horizStep L d).apply_symm_apply] at h
    calc φ ((horizStep L d).symm p) = φ ((horizStep L d).symm p) + (a : ZMod n) - (a : ZMod n) := by ring
      _ = φ p - (a : ZMod n) := by rw [← h]
  have hφ_vert_symm : ∀ p : Fin L × Fin d, φ ((vertStep L d s).symm p) = φ p - (b : ZMod n) := by
    intro p
    have h := hφ_vert ((vertStep L d s).symm p)
    rw [(vertStep L d s).apply_symm_apply] at h
    calc φ ((vertStep L d s).symm p) = φ ((vertStep L d s).symm p) + (b : ZMod n) - (b : ZMod n) := by ring
      _ = φ p - (b : ZMod n) := by rw [← h]
  let ψ : twistedTorusGraph L d s ≃g circulantFour n a b :=
    { toEquiv := e
      map_rel_iff' := by
        intro p q
        simp only [e, Equiv.ofBijective_apply, circulantFour, circulantFourZ, circulantGraph,
          twistedTorusGraph, Finset.mem_insert, Finset.mem_singleton]
        have hne : φ p ≠ φ q ↔ p ≠ q := hφ_inj.ne_iff
        have e1 : φ q - φ p = (a : ZMod n) ↔ q = horizStep L d p := by
          rw [← hφ_inj.eq_iff, hφ_horiz]
          exact sub_eq_iff_eq_add'
        have e2 : φ p - φ q = (a : ZMod n) ↔ q = (horizStep L d).symm p := by
          rw [← hφ_inj.eq_iff, hφ_horiz_symm]
          constructor
          · intro h; calc φ q = φ p - (φ p - φ q) := by ring
              _ = φ p - (a : ZMod n) := by rw [h]
          · intro h; rw [h]; ring
        have e3 : φ q - φ p = (b : ZMod n) ↔ q = vertStep L d s p := by
          rw [← hφ_inj.eq_iff, hφ_vert]
          exact sub_eq_iff_eq_add'
        have e4 : φ p - φ q = (b : ZMod n) ↔ q = (vertStep L d s).symm p := by
          rw [← hφ_inj.eq_iff, hφ_vert_symm]
          constructor
          · intro h; calc φ q = φ p - (φ p - φ q) := by ring
              _ = φ p - (b : ZMod n) := by rw [h]
          · intro h; rw [h]; ring
        rw [hne, e1, e2, e3, e4]
        refine and_congr Iff.rfl ⟨?_, ?_⟩
        · rintro ((h | h) | (h | h))
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro (h | h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h) }
  exact ψ.symm

end TruthMines.CirculantEvenCycles
