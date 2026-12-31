module

public import TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
public import TruthMines.Core.NumberTheory.PowerFree.BinaryFormResidues
public import TruthMines.Results.RationalTwists.ManySquares

/-!
# An averaged local estimate

Count pairs of a modulus y² and an admissible residue class. A
representative of height O(Y²) may have a common divisor, but this
is prime to the modulus. Removing it allows the use of the global
weighted estimate, summed over possible common divisors.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {n : ℕ}

def inBlock (F : ℤ[X]) (n : ℕ) (Y : ℝ) (z : Point × ℕ) :=
  Y ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2*Y ∧
  ∃ p, prim p ∧ z.2^2 ∣ (form F n p).natAbs ∧ z.1 = residue (z.2^2) p

lemma exceptions : ∃ K : ℝ, 0 < K ∧ Bound (fun p => prim p ∧ marked f p = 0) K := by
  let s := (finite_zeros (marked_degree f) le_rfl).toFinset
  exact ⟨#s+1,by positivity,Bound.of_subset (s := s)
    (fun p hp => (Set.Finite.mem_toFinset _).mpr hp) (by linarith)⟩

private def reducedAt (n : ℕ) (H Y : ℝ) (z : Point × ℕ) :=
  regular f z.1 ∧ ht z.1 ≤ H ∧ Y ≤ (z.2 : ℝ) ∧ z.2^2 ∣ (form F n z.1).natAbs

private lemma regular_block (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 1 ≤ H → 0 < Y →
    Bound (fun z : Point × ℕ => ∃ g : ℕ, 1 ≤ g ∧ (g : ℝ) ≤ H ∧ ∃ q,
      reducedAt f n (H/g) Y (q,z.2) ∧ multiple g q = z.1) (C * H^(2+δ)/Y) := by
  let a := 2+δ
  have ha : 1 < a := by unfold a; linarith
  obtain ⟨C,hC,h⟩ := square_weight f hn hu hd
  refine ⟨C*series a,mul_pos hC (series_pos ha),?_⟩
  intro H Y hH hY
  have hp := zero_lt_one.trans_le hH
  let R (g : ℕ) (z : Point × ℕ) := ∃ q,
    reducedAt f n (H/g) Y (q,z.2) ∧ multiple g q = z.1
  let t := Icc 1 ⌊H⌋₊
  let w (g : ℕ) := C*H^a/Y * (g : ℝ)^(-a)
  have hg (g : ℕ) (hg : g ∈ t) : Bound (R g) (w g) := by
    obtain ⟨hg,hle⟩ := mem_Icc.mp hg
    have hg' : 0 < (g : ℝ) := by positivity
    have h₀ : 1 ≤ H/g := (one_le_div hg').mpr ((Nat.cast_le.mpr hle).trans (Nat.floor_le hp.le))
    have hb : Bound (reducedAt f n (H/g) Y) (C*(H/g)^a/Y) := by
      intro s hs
      rw [le_div_iff₀ hY]
      calc
        _ = ∑ _z ∈ s, Y := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ z ∈ s, (z.2 : ℝ) := sum_le_sum (fun z hz => (hs _ hz).2.2.1)
        _ ≤ _ := h _ h₀ s (fun z hz =>
          ⟨(hs _ hz).1,(hs _ hz).2.1,(hs _ hz).2.2.2⟩)
    refine ((hb.map (fun z => (multiple g z.1,z.2))).weaken (B := w g) ?_).mono ?_
    · unfold w
      rw [div_rpow hp.le hg'.le,rpow_neg hg'.le]
      exact le_of_eq (by ring)
    rintro z ⟨q,hq,he⟩
    exact ⟨(q,z.2),hq,Prod.ext he rfl⟩
  refine ((Bound.union hg).weaken (B := C*series a*H^(2+δ)/Y) ?_).mono ?_
  case refine_2 =>
    rintro z ⟨g,hg,hg',hq⟩
    exact ⟨g,mem_Icc.mpr ⟨hg,Nat.le_floor hg'⟩,hq⟩
  have hs : Summable (fun g : ℕ => (g : ℝ)^(-a)) := summable_nat_rpow.mpr (by linarith)
  unfold w
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (hs.sum_le_tsum t (by intros; positivity))
    (show 0 ≤ C*H^a/Y by positivity)).trans_eq
  change C*H^a/Y*series a = C*series a*H^a/Y
  ring

include f in
theorem block_size (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      Bound (inBlock F n Y) (C * Y^(3+2*δ)) := by
  obtain ⟨A,hA,h⟩ := regular_block f hn hu hd
  obtain ⟨K,hK,k⟩ := exceptions f
  refine ⟨A*8^(2+δ)+16*K,by positivity,?_⟩
  intro Y hY
  let H := 8*Y^2
  have hp := zero_lt_one.trans_le hY
  have hH : 1 ≤ H := by unfold H; nlinarith
  have hb := ((Bound.naturals (zero_le_one.trans hH)).product
    (k.product (Bound.naturals (show 0 ≤ 2*Y by positivity)))).map
    (fun z => (multiple z.1 z.2.1,z.2.2))
  refine ((h H Y hH hp).or hb).weaken ?_ |>.mono ?_
  · rw [add_mul]
    apply add_le_add
    · unfold H
      rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg _),← rpow_natCast_mul hp.le,
        div_le_iff₀ hp]
      conv_rhs => rhs; rw [← rpow_one Y]
      rw [mul_assoc, ← rpow_add hp]
      norm_num
      exact le_of_eq (by rw [show (2 : ℝ)*(2+δ) = 3+2*δ+1 by ring]; ring)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hY (show (3:ℝ) ≤ 3+2*δ by linarith))
        (by positivity : 0 ≤ 16*K))
    norm_num
    unfold H
    exact le_of_eq (by ring)
  rintro ⟨r,y⟩ ⟨hy,h₂,p,hp',hd',he⟩
  change Y ≤ (y : ℝ) at hy
  change (y : ℝ) ≤ 2*Y at h₂
  have hy' : 1 ≤ y := by exact_mod_cast hY.trans hy
  obtain ⟨g,q,hg,hq,hu',hr⟩ := reduce_residue hp' hy' hd'
  have he' : r = multiple g q := he.trans hr
  have ht : (g : ℝ) * ht q ≤ H := by
    rw [← ht_multiple,← hr]
    refine (residue_bound (pow_pos hy' _) p).trans ?_
    rw [Nat.cast_pow]
    unfold H
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg y) h₂ 2]
  have hg' := (le_mul_of_one_le_right (Nat.cast_nonneg _) (ht_one hq)).trans ht
  by_cases hm : marked f q = 0
  · exact Or.inr ⟨(g,q,y),⟨⟨hg,hg'⟩,⟨hq,hm⟩,hy',h₂⟩,Prod.ext he'.symm rfl⟩
  exact Or.inl ⟨g,hg,hg',q,⟨⟨hq,hm⟩,(le_div_iff₀' (by positivity)).mpr ht,hy,hu'⟩,he'.symm⟩

end RationalTwists
