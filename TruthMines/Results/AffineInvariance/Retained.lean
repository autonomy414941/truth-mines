module

public import TruthMines.Results.AffineInvariance.Family

/-! # The loss under right composition -/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset
open scoped Classical

variable {p K Q a t : ℕ} [Fact p.Prime]

def middle (Q : ℕ) :=
  Ico (↑(Q ^ 2 : ℕ) : ℤ) ((↑(Q ^ 3 : ℕ) : ℤ) - ↑(Q ^ 2 : ℕ))

def kept (Q a : ℕ) := Q.divisors.filter fun m => a ∣ m

def interior (Q a : ℕ) := ((univ : Finset Bool) ×ˢ kept Q a) ×ˢ middle Q

lemma middle_card (hQ : 2 ≤ Q) : (middle Q).card + 2 * Q ^ 2 = Q ^ 3 := by
  have he : 2 * Q ^ 2 ≤ Q ^ 3 := by rw [pow_succ' Q 2]; gcongr
  rw [middle, Int.card_Ico]
  omega

lemma interior_sub : interior Q a ⊆ indices Q := by
  intro u hu
  obtain ⟨hm,hj⟩ := mem_product.mp hu
  obtain ⟨hs,hm⟩ := mem_product.mp hm
  obtain ⟨h0,h1⟩ := mem_Ico.mp hj
  exact mem_product.mpr ⟨mem_product.mpr ⟨hs, (mem_filter.mp hm).1⟩,
    mem_Ico.mpr ⟨by omega, by omega⟩⟩

lemma interior_loss (hs : 2 * Q < p) (hj : 2 * Q ^ 3 < p) (hQ : 2 ≤ Q) (ht : t ≤ Q)
    (ha : t * (missing Q a).card ≤ 2 * Q.divisors.card) :
    t * (maps p Q \ (interior Q a).image (encode p)).card ≤ 4 * (maps p Q).card := by
  have hsub : (interior Q a).image (encode p) ⊆ maps p Q := image_subset_image interior_sub
  have hm := middle_card hQ
  have hk : (kept Q a).card + (missing Q a).card = Q.divisors.card :=
    card_filter_add_card_filter_not _
  have hx : (interior Q a).card = 2 * (kept Q a).card * (middle Q).card := by
    rw [interior, card_product, card_product, card_univ, Fintype.card_bool]
  have hc : (maps p Q \ (interior Q a).image (encode p)).card =
      2 * (missing Q a).card * Q ^ 3 + 2 * (kept Q a).card * (2 * Q ^ 2) := by
    apply Nat.add_right_cancel (m := ((interior Q a).image (encode p)).card)
    rw [card_sdiff_add_card_eq_card hsub, maps_card hs hj,
      card_image_of_injOn ((encode_inj hs hj).mono (show (↑(interior Q a) : Set Index) ⊆
        ↑(indices Q) from interior_sub)), hx, ← hk]
    nlinarith [congrArg (fun z => 2 * (kept Q a).card * z) hm]
  rw [hc, maps_card hs hj]
  have hk' : (kept Q a).card ≤ Q.divisors.card := by omega
  have he := Nat.mul_le_mul_right (Q ^ 2) (Nat.mul_le_mul ht hk')
  nlinarith [Nat.mul_le_mul_right (Q ^ 3) ha]

lemma shift_stays {j d b : ℤ} (hj : j ∈ middle Q)
    (hd : d.natAbs ≤ Q) (hb : b.natAbs ≤ Q) : j - d * b ∈ shifts Q := by
  have hm : (d * b).natAbs ≤ Q ^ 2 := by rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hd hb
  obtain ⟨h0,h1⟩ := mem_Ico.mp hj
  exact mem_Ico.mpr ⟨by omega, by omega⟩

lemma interior_comp {u : Index} {a b : ℤ} (hu : u ∈ interior Q a.natAbs)
    (hb : b.natAbs ≤ Q) :
    ∃ g ∈ maps p Q, ∀ x, act g ((a : ZMod p) * x + b) = act (encode p u) x := by
  obtain ⟨hm,hj⟩ := mem_product.mp hu
  obtain ⟨hm,hd⟩ := mem_filter.mp (mem_product.mp hm).2
  have he : a ∣ signed u.1.1 u.1.2 := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  obtain ⟨d,hd'⟩ := he
  have he' : d.natAbs ∣ u.1.2 := by
    have := congrArg Int.natAbs hd'
    rw [signed_natAbs, Int.natAbs_mul] at this
    exact this.symm ▸ dvd_mul_left _ _
  have hdQ : d.natAbs ∈ Q.divisors :=
    Nat.mem_divisors.mpr ⟨he'.trans (Nat.dvd_of_mem_divisors hm), Nat.ne_zero_of_mem_divisors hm⟩
  refine ⟨_, mem_maps hdQ (shift_stays hj (Nat.divisor_le hdQ) hb), fun x => ?_⟩
  simp only [act, encode, hd', Int.cast_sub, Int.cast_mul]
  ring

lemma maps_retained (hK : 2 ≤ K) (hQ : Q = Nat.lcmUpto K ^ t) (hk : K ≤ Q)
    (ht : t ≤ Q) (hs : 2 * Q < p) (hj : 2 * Q ^ 3 < p) :
    retained (maps p Q) K t := by
  rintro a b ⟨ha, haK, hbK⟩
  obtain ⟨u,hu,rfl⟩ := small_repr haK
  obtain ⟨v,hv,rfl⟩ := small_repr hbK
  have hp : 0 < u.natAbs := Int.natAbs_pos.mpr (fun he => ha (by rw [he, Int.cast_zero]))
  have hcount : t * (missing Q u.natAbs).card ≤ 2 * Q.divisors.card := by
    rw [hQ]
    exact missing_bound t hK hp hu
  refine ⟨_, image_subset_image (interior_sub (a := u.natAbs)),
    interior_loss hs hj (hK.trans hk) ht hcount, ?_⟩
  intro f hf
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hf
  exact interior_comp hw (hv.trans hk)

end TruthMines.Results.AffineInvariance
