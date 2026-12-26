module

public import TruthMines.Results.AbcCounting.Lines
public import TruthMines.Results.AbcCounting.LargeDivisors

/-!
# Primitive triples from points with small common divisor

The extra factor X^σ in each modulus lets us divide by any g ≤ X^σ
while retaining the individual constraints, even for small entries.
The ordered primitive triple together with g recovers the lattice
point. Thus at worst another factor X^σ is lost in the count.
-/

open Filter Real Finset TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.AbcCounting

@[expose] public noncomputable section

namespace TruthMines.Results.AbcCounting.Moduli

/-- Required lower sizes of the three pairwise coprime moduli. -/
def Sized (M : Moduli) (a b c σ X : ℝ) : Prop :=
  2 * X ^ (1 - a + σ) ≤ M.a ∧ 3 * X ^ (1 - b + σ) ≤ M.b ∧
  5 * X ^ (1 - c + σ) ≤ M.c

private lemma restriction {p X a σ x m r : ℝ} (hp : 0 < p) (hX : 0 < X)
    (ha : a ≤ 1) (hx : 0 < x) (hx' : x ≤ X) (hr : 0 ≤ r)
    (hm : p * X ^ (1 - a + σ) ≤ m) (h : r * m ≤ p * X ^ σ * x) :
    r ≤ x ^ a := by
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos hp (rpow_pos_of_pos hX σ))
    (rpow_pos_of_pos hx (1 - a)))
  rw [rpow_add hX] at hm
  calc
    _ = r * (p * (x ^ (1 - a) * X ^ σ)) := by ring
    _ ≤ r * (p * (X ^ (1 - a) * X ^ σ)) := by gcongr
    _ ≤ r * m := mul_le_mul_of_nonneg_left hm hr
    _ ≤ p * X ^ σ * x := h
    _ = _ := by
      rw [mul_left_comm (x ^ a), ← rpow_add hx, add_sub_cancel, rpow_one]

private lemma restrict_entry {p m g : ℕ} {a X σ : ℝ} {x : ℤ} (hp : 0 < p)
    (hX : 0 < X) (ha : a ≤ 1) (hx : 0 < x.natAbs) (hx' : (x.natAbs : ℝ) ≤ X)
    (hg : 0 < g) (hg' : (g : ℝ) ≤ X ^ σ) (hm : p * X ^ (1 - a + σ) ≤ m)
    (hc : ABC.radical x.natAbs * m ≤ p * Nat.gcd g m * x.natAbs) :
    Restricted a x := by
  apply restriction (Nat.cast_pos.mpr hp) hX ha (Nat.cast_pos.mpr hx) hx'
    (Nat.cast_nonneg _) hm
  have hd : (Nat.gcd g m : ℝ) ≤ X ^ σ :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hg (Nat.gcd_dvd_left _ _))).trans hg'
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p)) (Nat.cast_nonneg _))
  exact_mod_cast hc

variable {M : Moduli} {a b c X σ : ℝ}

lemma to_mazur (hX : 0 < X) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hm : M.Sized a b c σ X) {u : Signed} (hu : M.Member X u)
    (hg : (common u : ℝ) ≤ X ^ σ) :
    reduce (common u) u ∈ mazur a b c X := by
  have h := primitive_reduce hu.1
  have hg' := common_pos hu.1
  have hs : M.Member X (dilate (common u) (reduce (common u) u)) := by rwa [recover hu.1]
  have hp := (ratio_cap hs hg' h.1).1
  obtain ⟨h₁,h₂,h₃⟩ := peak_le.mp hp
  obtain ⟨ha',hb',hc'⟩ := magnitude_pos h.1
  obtain ⟨c₁,c₂,c₃⟩ := costs hs hg' h.1
  refine ⟨h,hp,restrict_entry (by decide : 0 < 2) hX ha ha' h₁ hg' hg ?_ c₁,
    restrict_entry (by decide : 0 < 3) hX hb hb' h₂ hg' hg ?_ c₂,
    restrict_entry (by decide : 0 < 5) hX hc hc' h₃ hg' hg ?_ c₃⟩
  · simpa only [Nat.cast_ofNat] using hm.1
  · simpa only [Nat.cast_ofNat] using hm.2.1
  · simpa only [Nat.cast_ofNat] using hm.2.2

lemma count_small (hX : 0 < X) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hm : M.Sized a b c σ X) (s : Finset Signed)
    (hs : ∀ u ∈ s, M.Member X u) (hg : ∀ u ∈ s, (common u : ℝ) ≤ X ^ σ) :
    (#s : ℝ) ≤ X ^ σ * ((mazur a b c X).ncard : ℝ) := by
  classical
  have hf := mazur_finite a b c X
  let f := fun u : Signed => (common u, reduce (common u) u)
  have he (u) (hu : u ∈ s) : dilate (f u).1 (f u).2 = u := recover (hs u hu).1
  have hi : Set.InjOn f s := fun i hu j hv heq =>
    (he _ hu).symm.trans ((congrArg (fun z => dilate z.1 z.2) heq).trans (he _ hv))
  have hm' : Set.MapsTo f s (↑(Icc 1 ⌊X ^ σ⌋₊ ×ˢ hf.toFinset : Finset (ℕ × Signed))) := fun i hu =>
    mem_product.mpr ⟨mem_Icc.mpr ⟨common_pos (hs i hu).1,Nat.le_floor (hg i hu)⟩,
      hf.mem_toFinset.mpr (to_mazur hX ha hb hc hm (hs i hu) (hg i hu))⟩
  have hc' := card_le_card_of_injOn f hm' hi
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc'
  rw [Set.ncard_eq_toFinset_card _ hf]
  apply (Nat.cast_le.mpr hc').trans
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)

theorem weighted_lower (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hσ : 0 < σ) (h : SignedBound (σ / 8)) :
    ∀ᶠ X : ℝ in atTop, ∀ M : Moduli, M.Sized a b c σ X →
      48 * (M.volume : ℝ) ≤ X^2 → 32 * ((M.a : ℝ) + M.b + M.c) ≤ X →
      X^2 ≤ 16 * (X ^ σ * ((mazur a b c X).ncard : ℝ)) * M.volume := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), discard hσ h] with X hX hd M hm hv ht
  obtain ⟨s,hs,hn⟩ := M.many hX.le hv ht
  let P := fun u : Signed => (common u : ℝ) ≤ X ^ σ
  have hs' (u) (hu : u ∈ s.filter P) := hs u (mem_filter.mp hu).1
  have hl := count_small hX ha hb hc hm _ hs' (fun _ hu => (mem_filter.mp hu).2)
  have hu := hd M (s.filter fun u => ¬P u)
    (fun _ hi => hs _ (mem_filter.mp hi).1) (fun _ hi => lt_of_not_ge (mem_filter.mp hi).2)
  have he := congrArg (Nat.cast (R := ℝ)) (card_filter_add_card_filter_not (s := s) P)
  rw [Nat.cast_add] at he
  rw [← he] at hn
  linarith only [hn, hu, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) M.volume)]

end TruthMines.Results.AbcCounting.Moduli
