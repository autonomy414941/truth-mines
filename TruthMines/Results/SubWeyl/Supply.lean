module

public import TruthMines.Results.SubWeyl.Box

/-!
# Supply of simultaneous shifts

Apply the pigeonhole principle to a large square of integer pairs.
We only control the differences inside a cell. This avoids any reduction
theory for units and allows the two side lengths to vary independently.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Finset

private theorem pigeon {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    {g : α → β} (hn : s.Nonempty) (h : ∀ i ∈ s, g i ∈ t) :
    ∃ u : Finset α, (s.card : ℝ) ≤ t.card * (u.card : ℝ) ∧
      ∀ x ∈ u, ∀ y ∈ u, g x = g y := by
  obtain ⟨a,ha⟩ := hn
  let f := fun j => (s.filter (fun i => g i = j)).card
  obtain ⟨b,_,hb⟩ := t.exists_max_image f ⟨g a,h _ ha⟩
  refine ⟨s.filter (fun i => g i = b), ?_, ?_⟩
  · have e : ∑ j ∈ t, f j = s.card := by
      simpa [f] using sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))
    have hc : s.card ≤ t.card * f b := by
      rw [← e]
      simpa using (sum_le_sum (s := t) (g := fun _ => f b) hb)
    exact_mod_cast hc
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

private theorem bins_width {u a : ℝ} (ha : 0 < a) (hu : a ≤ u) :
    ((bins (u/a)).card : ℝ) ≤ 4*u/a := by
  have h1 := (one_le_div ha).mpr hu
  refine (bin_count (by linarith : 0 ≤ u/a)).trans ?_
  rw [mul_div_assoc]
  linarith

private theorem narrow {x y a : ℝ} (ha : 0 < a)
    (h : ⌊x/a⌋ = ⌊y/a⌋) : |x-y| ≤ a := by
  have hg := bin_gap h
  rw [← sub_div, abs_div, abs_of_pos ha, div_lt_one ha] at hg
  exact hg.le

def Angle.loss (A : Angle) := 16 * (1+A.d)^2

theorem Angle.loss_pos (A : Angle) : 0 < A.loss := by
  unfold loss
  have := A.pos
  positivity

theorem Angle.supply (A : Angle) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ u : Finset Points, r*s ≤ A.loss*u.card ∧ ∀ z ∈ u, ∀ w ∈ u,
      |line A.d (z-w)| ≤ r ∧ |line (-A.d) (z-w)| ≤ s := by
  have hd := A.pos
  obtain ⟨N,hN⟩ := exists_nat_gt (max r s)
  have hrn := lt_of_le_of_lt (le_max_left _ _) hN
  have hsn := lt_of_le_of_lt (le_max_right _ _) hN
  have hn : 0 < (N : ℝ) := hr.trans hrn
  let L := (1+A.d)*N
  have hl : (N : ℝ) ≤ L := by dsimp [L]; nlinarith
  let I := Ico (0 : ℤ) (N : ℤ)
  have hi : I.card = N := by simp [I,Int.card_Ico]
  have h0 : I.Nonempty := card_pos.mp (hi.symm ▸ (by exact_mod_cast hn : 0 < N))
  let S := I ×ˢ I
  let T := bins (L/r) ×ˢ bins (L/s)
  let g := fun z : Points => (⌊line A.d z/r⌋,⌊line (-A.d) z/s⌋)
  have ht : ∀ z ∈ S, g z ∈ T := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    have hbound : ∀ i ∈ I, |(i : ℝ)| ≤ N := by
      intro i h
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
      rw [abs_of_nonneg (by exact_mod_cast h₁)]
      exact_mod_cast h₂.le
    have hline : ∀ d : ℝ, |d| = A.d → |line d z| ≤ L := by
      intro d he
      refine (abs_add_le (z.1 : ℝ) (d * z.2)).trans ?_
      rw [abs_mul, he, show L = N + A.d*N by dsimp [L]; ring]
      exact add_le_add (hbound _ hx) (mul_le_mul_of_nonneg_left (hbound _ hy) hd.le)
    refine mem_product.mpr ⟨bin_mem ?_, bin_mem ?_⟩
    · rw [abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right (hline _ (abs_of_pos hd)) hr.le
    · rw [abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right (hline _ (by rw [abs_neg, abs_of_pos hd])) hs.le
  obtain ⟨u,hu,hg⟩ := pigeon (h0.product h0) ht
  refine ⟨u,?_,?_⟩
  · simp only [T,card_product,hi,Nat.cast_mul] at hu
    have hprod := mul_le_mul
      (bins_width hr (hrn.le.trans hl)) (bins_width hs (hsn.le.trans hl))
      (Nat.cast_nonneg _) (by have := hn.trans_le hl; positivity)
    have h1 := hu.trans (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _))
    rw [div_mul_div_comm, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hr hs)] at h1
    apply le_of_mul_le_mul_left _ (mul_pos hn hn)
    exact h1.trans_eq (by unfold L loss; ring)
  · intro z hz w hw
    rw [map_sub,map_sub]
    exact ⟨narrow hr (congrArg Prod.fst (hg z hz w hw)),
      narrow hs (congrArg Prod.snd (hg z hz w hw))⟩

theorem Frame.supply (A : Angle) {B : Frame} (hb : 0 < B.vol)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ u : Finset Points, r*s*B.vol ≤ A.loss*u.card ∧
      ∀ z ∈ u, ∀ w ∈ u, z-w ∈ B.box A r s := by
  have hx := abs_pos.mpr (left_ne hb)
  have hy := abs_pos.mpr (right_ne hb)
  obtain ⟨u,hu,hg⟩ := A.supply (mul_pos hr hx) (mul_pos hs hy)
  refine ⟨u, le_trans (le_of_eq (by unfold vol; ring)) hu, ?_⟩
  intro z hz w hw
  obtain ⟨h₁,h₂⟩ := hg z hz w hw
  change |line _ (z-w) / B.a| ≤ r ∧ |line _ (z-w) / B.b| ≤ s
  rw [abs_div,abs_div,div_le_iff₀ hx,div_le_iff₀ hy]
  exact ⟨h₁,h₂⟩

end TruthMines.Results.SubWeyl
