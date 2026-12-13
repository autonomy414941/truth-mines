import TruthMines.CubicSurfaces.Slope

/-! # Generic classes on a cubic surface -/

open Finset MvPolynomial Filter
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {X K d l n : ℕ}

lemma choose_lifts (h : F.IsHomogeneous 3) {s : Finset Point}
    (hs : ∀ x ∈ s, Chart F (X^K) x)
    (hi : Set.InjOn (fun x => frame x ℚ) s) :
    ∃ r : Finset Point, r ⊆ s ∧ Set.InjOn proj r ∧ #s ≤ 3 * #r := by
  obtain ⟨r,hr,hp,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := proj)
    (s : Set Point) (s.image proj) (by rw [coe_image]; exact Set.surjOn_image _ _)
  refine ⟨r,hr,hp,?_⟩
  have hh (x) (hx : x ∈ s) :
      (x 3 : ℚ) ≠ 0 ∧ eval x F = 0 ∧ (part F 2 x : ℚ) ≠ 0 :=
    ⟨by exact_mod_cast (hs x hx).last,(hs x hx).zero,by exact_mod_cast (hs x hx).regular⟩
  have hd := projection_card h hh
  simp only [planeImage_rat] at hd
  rw [← card_image_of_injOn hp,he,← card_image_of_injOn hi]
  exact hd

theorem extract (h : F.IsHomogeneous 3) (hl : budget n ≤ l)
    (hk : budget n + (K+3) ≤ stock l n) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (s : Finset Point), (∀ x ∈ s, Chart F (X^K) x) →
      Set.InjOn (fun x => frame x ℚ) s → 3 * X^stock l n ≤ #s →
      ∃ (v : Finset Point) (t : Finset ℕ), (∀ x ∈ v, Chart F (X^K) x) ∧
        0 < #v ∧ Sparse proj d v X ∧ #t = n ∧ Close X l (label F X K) v t := by
  filter_upwards [curve_bound h K d,prime_supply l,eventually_ge_atTop 3,
    eventually_ge_atTop (64*(labelCost K F+1)),eventually_ge_atTop (2*(2*d+1)^2),
    eventually_ge_atTop n] with X hc hpr hX hC hd hn s hs hi hh
  obtain ⟨r,hr,hπ,hr'⟩ := choose_lifts h hs hi
  have hsize := Nat.le_of_mul_le_mul_left (hh.trans hr') (by decide)
  have gs (x) (hx : x ∈ r) := hs x (hr hx)
  have sp : Sparse proj d r (X^budget n) := by
    intro p hp hg
    refine le_trans (Nat.mul_le_mul_left _ (hc r gs hπ p hp hg)) ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega) hk).trans hsize
  have hn' : #((∅ : Finset ℕ)) + n ≤ X^l := by
    simp only [card_empty,zero_add]
    exact hn.trans (Nat.le_self_pow (by have := budget_pos n; omega) X)
  obtain ⟨v,t,hv,hn,hs,ht,_,ht'⟩ :=
    iterate_sieve (label_good hX gs hπ) hπ hl hC hd hsize sp hpr ∅ hn'
  exact ⟨v,t,fun x hx => gs x (hv hx),hn,hs,ht,ht'⟩

end CubicSurfaces
