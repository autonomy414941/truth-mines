import TruthMines.CirculantBases.Directions
import TruthMines.CirculantBases.Restricted
import Mathlib.Data.Int.Interval

/-!
# Lifting a restricted basis to a family of cyclic bases

A label a gives a progression a + t v in ℤ/(w q^k). The labels determine
the residue mod w, then the short digits in the chosen directions correct
the sum by any multiple of w. No coprimality of w and q is needed.
-/

open Finset

namespace CirculantBases

variable {ι : Type} [Fintype ι] {k b w : ℕ}

/-- An additive basis with at most d elements. For b = 2 it must be
symmetric. Zero is allowed and counts towards the budget if present. -/
def HasBasis (k b d n : ℕ) : Prop :=
  ∃ S : Finset (ZMod n), #S ≤ d ∧ (b = 2 → ∀ x ∈ S, -x ∈ S) ∧
    ∀ x : ZMod n, ∃ y : Fin k → ZMod n, (∀ i, y i ∈ S) ∧ ∑ i, y i = x

omit [Fintype ι] in
private lemma discrepancy {n : ℕ} [NeZero w] [NeZero n] (a : ι → ZMod w)
    (ha : Restricted k b w a) (x : ZMod n) :
    ∃ (e : Fin k ↪ ι) (s : Fin k → Fin b) (z : ℤ),
      (∑ i, (sign (s i) : ZMod n) * (a (e i)).val) + w * z = x := by
  obtain ⟨e,s,hs⟩ := ha x.val
  let y := ∑ i, sign (s i) * ((a (e i)).val : ℤ)
  have he : (((x.val : ℤ) - y : ℤ) : ZMod w) = 0 := by
    simp [y, hs]
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  refine ⟨e,s,z,?_⟩
  have ht := congrArg (Int.cast : ℤ → ZMod n) (show y + (w : ℤ) * z = x.val by omega)
  simpa [y] using ht

private lemma lift (hk : 0 < k) (hw : 0 < w) (a : ι → ZMod w) (ha : Restricted k b w a) :
    ∃ D C : ℕ, 0 < D ∧ ∀ q : ℕ, C < q → D.Coprime q →
      HasBasis k b (b * Fintype.card ι * (q + C + 1)) (w * q ^ k) := by
  classical
  have : NeZero w := ⟨hw.ne'⟩
  obtain ⟨D,C,hD,H⟩ := simultaneous_directions (ι := ι) hk
  refine ⟨D,C,hD,fun q hq hcop => ?_⟩
  have hq' : 0 < q := by omega
  have : NeZero (w * q ^ k) := ⟨by positivity⟩
  obtain ⟨v,hv⟩ := H w q hq hcop
  let R : ℤ := ((q : ℤ) + C) / 2
  let T := Icc (-R) R
  let g (p : (Fin b × ι) × ℤ) : ZMod (w * q ^ k) :=
    (sign p.1.1 : ZMod (w * q ^ k)) * (a p.1.2).val + p.2 * v p.1.2
  let S := (univ ×ˢ T).image g
  refine ⟨S, ?_, ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin]
    apply Nat.mul_le_mul_left
    unfold T R
    rw [Int.card_Icc]
    omega
  · intro hb x hx
    obtain ⟨⟨⟨s,i⟩,t⟩,ht,rfl⟩ := mem_image.mp hx
    have ht' : -R ≤ t ∧ t ≤ R := mem_Icc.mp (mem_product.mp ht).2
    let s' : Fin b := ⟨1 - s.val, by omega⟩
    have hs : sign s' = -sign s := by
      unfold sign
      dsimp [s']
      split <;> split <;> omega
    refine mem_image.mpr ⟨((s',i),-t),mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ?_⟩,?_⟩
    · change -R ≤ -t ∧ -t ≤ R
      omega
    · simp [g, hs, add_comm]
  · intro x
    obtain ⟨e,s,z,hz⟩ := discrepancy a ha x
    obtain ⟨t,ht,he⟩ := hv e z
    refine ⟨fun i => g ((s i,e i),t i),fun i => ?_,?_⟩
    · refine mem_image.mpr ⟨_,mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ?_⟩,rfl⟩
      change -R ≤ t i ∧ t i ≤ R
      specialize ht i
      have := le_abs_self (t i)
      have := neg_le_abs (t i)
      unfold R
      omega
    · simp only [g, sum_add_distrib, he, hz]

/-- Every sufficiently large budget is attained up to one additional
direction's worth of slack. The admissible radices include 1 mod D. -/
private lemma radix (M C D : ℕ) (hM : 0 < M) (hD : 0 < D) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ q : ℕ, C < q ∧ D.Coprime q ∧
      M * (q + C + 1) ≤ d ∧ d ≤ (M + 1) * q := by
  let L := M * (D + C + 2) + C + 1
  refine ⟨M * (L + D + C + 2),fun d hd => ?_⟩
  let u := d / M
  have hu : L + D + C + 2 ≤ u := (Nat.le_div_iff_mul_le hM).mpr (by rwa [mul_comm])
  let q := D * ((u - (C + 2)) / D) + 1
  have hbounds : u < q + C + 1 + D ∧ q + C + 1 ≤ u := by
    have h := Nat.mod_add_div (u - (C + 2)) D
    have h' := Nat.mod_lt (u - (C + 2)) hD
    unfold q
    omega
  have hL : L ≤ q := by omega
  refine ⟨q, by unfold L at hL; omega, ?_, ?_, ?_⟩
  · unfold q
    rw [Nat.coprime_mul_left_add_right]
    simp
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hM).mp hbounds.2
  · have hh := (Nat.div_lt_iff_lt_mul hM).mp hbounds.1
    unfold L at hL
    nlinarith

/-- Lift an arbitrary restricted basis. The coefficient b counts the
available signs, so each index costs at most b progressions. -/
theorem lift_restricted (hk : 0 < k) (hw : 0 < w) (a : ι → ZMod w)
    (ha : Restricted k b w a) (hm : 0 < b * Fintype.card ι) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ q : ℕ, 0 < q ∧
      d ≤ (b * Fintype.card ι + 1) * q ∧ HasBasis k b d (w * q ^ k) := by
  obtain ⟨D,C,hD,H⟩ := lift hk hw a ha
  obtain ⟨d₀,h⟩ := radix _ C _ hm hD
  refine ⟨d₀,fun d hd => ?_⟩
  obtain ⟨q,hq,hcop,hlo,hhi⟩ := h d hd
  obtain ⟨S,hs,hS⟩ := H q hq hcop
  exact ⟨q,by omega,hhi,S,hs.trans hlo,hS⟩

end CirculantBases
