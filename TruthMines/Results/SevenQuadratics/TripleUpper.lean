module

public import TruthMines.Results.SevenQuadratics.Vertical

/-!
# An obstruction to large sets of parameters with additive projections

With three independent rows in the frequency coordinates, a thin frequency
projection in each of the three rows already contradicts the parameter count.
-/

@[expose] public section

open Finset
open scoped Classical Pointwise
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K : ℕ} [NeZero q] {Q : Form} {E : Finset (Param (ZMod q))}

lemma cross_ne {i j : I} (h : Q.separates i j) :
    cross (Q.scale 4 j * Q.scale 3 i) (Q.scale 3 j * Q.scale 4 i) ≠ 0 := by
  simp only [cross, Prod.fst_mul, Prod.snd_mul, Form.scale, sub_ne_zero]
  unfold Form.separates at h
  intro he
  apply h
  exact (by
    calc
      _ = Q.coord L 4 j * Q.coord L 3 i * (Q.coord Q.N 3 j * Q.coord Q.N 4 i) := by ring
      _ = _ := he.symm
      _ = _ := by ring)

lemma Spread.small_frequencies (hQ : Q.Generic) (hs : Spread Q E K) (i : I) (hi : i < 3) :
    #((records Q E i).image Prod.snd) ≤ K ^ freqExp (Q.height ^ 2) := by
  obtain ⟨j,k,ho⟩ := choose_order hi
  have hj := ho.bounds.2.1
  have hj3 := hQ.bounded hj (show (3 : I) ≤ 3 by decide)
  have hj4 := hQ.bounded hj (show (3 : I) ≤ 4 by decide)
  have hi3 := hQ.bounded hi (show (3 : I) ≤ 3 by decide)
  have hi4 := hQ.bounded hi (show (3 : I) ≤ 4 by decide)
  have hu := small_mixed hQ hs ho (show (3:I) ≤ 3 by decide) hj4
  have hv := small_mixed hQ hs ho (show (3:I) ≤ 4 by decide) hj3
  rw [mul_comm (Q.scale 3 j) (Q.scale 4 j)] at hv
  let B := (records Q E j).image (dil (Q.scale 4 j * Q.scale 3 j))
  have hl : q ≤ K^5 * #B := by
    calc
      q ≤ K * #(records Q E j) := hs.full j
      _ ≤ K * ((Q.height^2)^2 * #B) := Nat.mul_le_mul_left _ ((hj4.mul hj3).image _)
      _ ≤ K * ((K^2)^2 * #B) := by gcongr; exact hs.height
      _ = _ := by ring
  exact frequency_bound hs.two (Nat.pow_le_pow_left hs.height _) (hj4.mul hi3) (hj3.mul hi4)
    (cross_ne (hQ.sep i j hi hj ho.bounds.2.2)) (hs.projections i) (hs.full i)
    (card_image_le.trans (hs.projections j).card_le) hl hu hv

lemma count_by_frequency (hQ : Q.Generic) (hg : ∀ p ∈ E, Q.good p) {m : ℕ}
    (hf : ∀ i : I, i < 3 → #((records Q E i).image Prod.snd) ≤ m) :
    #E ≤ Q.height * (q * m^3) := by
  let T (i : I) := (records Q E i).image Prod.snd
  let U := (univ : Finset (ZMod q)) ×ˢ T 0 ×ˢ T 1 ×ˢ T 2
  have hU : #U ≤ q * m^3 := by
    simp only [U,card_product,card_univ,ZMod.card]
    rw [pow_succ,sq,mul_comm (m*m)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hf 0 (by decide))
      (Nat.mul_le_mul (hf 1 (by decide)) (hf 2 (by decide))))
  let f (p : Param (ZMod q)) (i : I) := (Q.obs i p).2
  have he (p) (hp : p ∈ E) (i : I) : f p i ∈ T i :=
    mem_image_of_mem Prod.snd (mem_image_of_mem (Q.obs i) hp)
  refine le_trans ?_ (Nat.mul_le_mul (height_first Q).2 hU)
  apply count (s := E) (t := U) (fun p ↦ (p.1, f p 0, f p 1, f p 2))
    (fun p hp ↦ mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨he p hp 0,mem_product.mpr ⟨he p hp 1,he p hp 2⟩⟩⟩)
  intro w _ u hu hw
  have hr {p z} (hp : p ∈ u) (hz : z ∈ u) : p.1 = z.1 :=
    (Prod.mk.inj ((hw p hp).trans (hw z hz).symm)).1
  refine le_trans (count_inj Prod.snd (t := u.image Prod.snd)
    (fun p hp ↦ mem_image_of_mem _ hp) (fun p hp z hz ↦ Prod.ext (hr hp hz))) ?_
  apply count_frame Q hQ.n_det
  intro x hx y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have h := (hw p hp).trans (hw z hz).symm
  have hp' := hg p (hu hp)
  have hz' := hg z (hu hz)
  simp only [f, Form.obs, Prod.mk.injEq, ← hr hp hz, true_and, hp'.1.mul_right_inj] at h
  exact ⟨h.1,h.2.1,h.2.2,hp'.2.1.trans hz'.2.1.symm,hp'.2.2.trans hz'.2.2.symm⟩

def spreadExp (Q : Form) := 2 + freqExp (Q.height ^ 2) * 3

lemma Spread.obstruction (hQ : Q.Generic) (hs : Spread Q E K) :
    q ≤ K ^ spreadExp Q := by
  have hc := count_by_frequency hQ hs.valid (hs.small_frequencies hQ)
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos q)
  calc
    q*q = q^2 := by ring
    _ ≤ K * #E := hs.large
    _ ≤ K * (Q.height * (q * (K ^ freqExp (Q.height ^ 2)) ^ 3)) := Nat.mul_le_mul_left _ hc
    _ ≤ K * (K * (q * (K ^ freqExp (Q.height ^ 2)) ^ 3)) := by gcongr; exact hs.height
    _ = _ := by
      unfold spreadExp
      rw [pow_add K 2, pow_mul K _ 3]
      ring

/-- Uniform power obstruction. All five images have near-linear sizes,
small doubling and few possible frequencies at each shift. If the
numerators are spread, the parameter set must be power-small. -/
theorem projection_obstruction (hQ : Q.Generic) (hg : ∀ p ∈ E, Q.good p)
    (hk : Q.height ≤ K) (ht : #q.divisors ≤ K)
    (hM : Capped E (K*q)) (he : q ^ 2 ≤ K * #E)
    (hs : ∀ i, SparseGraph q K (records Q E i)) :
    q ≤ K ^ (9 * spreadExp Q) := by
  rw [pow_mul]
  exact (spread_of_graphs hQ hg hk ht hM he hs).obstruction hQ

end TruthMines.Results.SevenQuadratics
