module

public import TruthMines.Results.CirculantBases.Rate


/-!
# Bases for every sufficiently large prescribed target

The cyclic lifts initially give specific moduli. A short progression of
corrections makes it possible to prescribe the modulus, even with symmetry.
The same budget also suffices for nonnegative interval bases.
-/

@[expose] public section

open Finset Filter

namespace TruthMines.Results.CirculantBases

variable {k n d L N : ℕ}

private lemma change_modulus (hn : 0 < n) (hS : HasBasis k 2 d n)
    (hL : 2*(k+1) ≤ L) (hp : 0 < N) (hN : 2*N ≤ L*n) :
    HasBasis (k+1) 2 (d+(L+1)+L) N := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero N := ⟨hp.ne'⟩
  obtain ⟨S,hc,hs,h⟩ := hS
  obtain ⟨T,ht,hr,hcover,hsym,_⟩ := step_representatives S (hs rfl) 2
  let B := insert 0 T
  let I := Icc (-(L : ℤ)+1) ((L : ℤ)-1)
  let U := B ∪ I.image (fun j => (n : ℤ)*j)
  have hc' : #U ≤ d+(L+1)+L := by
    have hB : #B ≤ #T+1 := card_insert_le _ _
    have hi : #I = 2*L-1 := by unfold I; rw [Int.card_Icc]; omega
    apply (card_union_le _ _).trans
    apply le_trans (Nat.add_le_add_left card_image_le _)
    omega
  have hu : ∀ a ∈ U, -a ∈ U := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · apply mem_union_left
      rcases mem_insert.mp ha with rfl | ha
      · simp [B]
      exact mem_insert_of_mem (hsym rfl a ha)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have hj' := mem_Icc.mp hj
    exact mem_union_right _ (mem_image.mpr ⟨-j,mem_Icc.mpr (by omega),mul_neg _ _⟩)
  refine ⟨U.image Int.cast,card_image_le.trans hc',?_,fun x => ?_⟩
  · intro _ a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨-z,hu z hz,Int.cast_neg z⟩
  obtain ⟨y,hy,he⟩ := h x.val
  have hlift (i : Fin k) : ∃ z ∈ B, (z : ZMod n) = y i := by
    by_cases hi : y i = 0
    · exact ⟨0,mem_insert_self _ _,by simp [hi]⟩
    obtain ⟨z,hz,hval⟩ := hcover _ (hy i) hi
    exact ⟨z,mem_insert_of_mem hz,hval⟩
  choose z hz heq using hlift
  let a := ∑ i, z i
  have ha : |a| ≤ (k : ℤ)*n := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [show (k : ℤ)*n = ∑ _ : Fin k, (n : ℤ) by simp]
    apply sum_le_sum
    intro i _
    rcases mem_insert.mp (hz i) with hzero | hi
    · simp [hzero]
    have := hr _ hi
    exact abs_le.mpr ⟨by omega,by omega⟩
  have hdiv : (((x.val : ℤ) - a : ℤ) : ZMod n) = 0 := by simp [a,heq,he]
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiv
  have hj' : j ∈ I := by
    have hx : (x.val : ℤ) < N := by exact_mod_cast x.val_lt
    have h1 : 2 * (N : ℤ) ≤ L * (n : ℤ) := by exact_mod_cast hN
    have h2 : 2*((k : ℤ)+1) ≤ L := by exact_mod_cast hL
    have hn' : 0 < (n : ℤ) := by omega
    have := mul_le_mul_of_nonneg_right h2 hn'.le
    obtain ⟨hlo,hhi⟩ := abs_le.mp ha
    apply mem_Icc.mpr
    constructor
    · apply le_of_mul_le_mul_left _ hn'
      nlinarith
    · apply le_of_mul_le_mul_left _ hn'
      nlinarith
  refine ⟨Fin.cons (((n : ℤ)*j : ℤ) : ZMod N) (fun i => (z i : ZMod N)),?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun u => ?_) i
    · exact mem_image.mpr ⟨_,mem_union_right _ (mem_image.mpr ⟨j,hj',rfl⟩),rfl⟩
    exact mem_image.mpr ⟨_,mem_union_left _ (hz u),rfl⟩
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← Int.cast_sum, ← Int.cast_add]
    rw [show (n : ℤ)*j + (∑ i, z i) = x.val from sub_eq_iff_eq_add.mp hj |>.symm]
    simp

private lemma fit_budget (k F D : ℕ) (hF : 0 < F) :
    ∀ᶠ N : ℕ in atTop, ∃ d ≥ D, F*N ≤ d^(k+1) ∧ d^(k+1) ≤ 2*F*N := by
  filter_upwards [eventually_gt_atTop ((D+2*(k+1))^(k+1))] with N hN
  have hex : ∃ d : ℕ, F*N ≤ d^(k+1) := ⟨_,Nat.le_self_pow (Nat.succ_ne_zero _) _⟩
  let d := Nat.find hex
  have hlo : F*N ≤ d^(k+1) := Nat.find_spec hex
  have hd : D+2*(k+1) < d := by
    by_contra! h
    exact hN.not_ge ((Nat.le_mul_of_pos_left N hF).trans
      (hlo.trans (Nat.pow_le_pow_left h _)))
  have hh : (d-1)^(k+1) < F*N :=
    lt_of_not_ge (Nat.find_min hex (show d-1 < d by omega))
  refine ⟨d,by omega,hlo,?_⟩
  have hsl := power_slack (d-1) 1 (k+1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hsl
  rw [mul_assoc]
  exact hsl.trans (Nat.mul_le_mul_left _ hh.le)

/-- Every sufficiently large target N admits both a symmetric basis
modulo N and a postage basis through N, each within the given budget. -/
theorem prescribed_bound_proof (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop, ∃ d : ℕ, HasBasis (k+1) 2 d N ∧ Stamps (k+1) d N ∧
      d^(k+1) ≤ 16384*k^2*(k+1).factorial*N := by
  obtain ⟨D,H⟩ := factorial_bound_proof hk (b := 2) (by decide) le_rfl
  obtain ⟨d₀,A⟩ := allocate k (D+2)
  obtain ⟨d₁,P⟩ := postage_bound_proof hk
  let B := 8*(k+1)^2
  let F := 4096*k^2*(k+1).factorial
  have hF : 0 < F := by unfold F; positivity
  filter_upwards [fit_budget k (2*F) (d₀+d₁) (by positivity), eventually_gt_atTop 0]
    with N hN hp
  obtain ⟨d,hd,hlo,hhi⟩ := hN
  obtain ⟨r,hR,hr,hbudget,hpow⟩ := A d (by omega)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨n,hn,hS,hsize⟩ := H (B*r) (le_trans (by omega : D ≤ r) (Nat.le_mul_of_pos_left _ hB))
  have hbound : d^(k+1) ≤ F*((k+1)*r*n) := by
    apply hpow.trans
    change 2*(B*r)^(k+1) ≤ _
    unfold F
    rw [pow_succ, Nat.factorial_succ]
    apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (B*r) hsize))
    unfold B
    exact le_of_eq (by ring)
  have ht : 2*N ≤ (k+1)*r*n := by
    apply Nat.le_of_mul_le_mul_left _ hF
    rw [← mul_assoc, mul_comm F 2]
    exact hlo.trans hbound
  have hL : 2*(k+1) ≤ (k+1)*r := by nlinarith
  obtain ⟨S,hs,h⟩ := change_modulus hn hS hL hp ht
  obtain ⟨M,_,⟨U,hu,hU⟩,hm⟩ := P d (by omega)
  have hNM : N ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*F by positivity)
    apply (hlo.trans hm).trans
    unfold F
    rw [← mul_assoc,← mul_assoc]
    gcongr
    decide
  refine ⟨d,⟨S,hs.trans hbudget,h⟩,⟨U,hu,fun x hx => hU x (hx.trans hNM)⟩,hhi.trans ?_⟩
  unfold F
  exact le_of_eq (by ring)

/-- The optimal exponential scale also holds with the target prescribed.
The converse holds for every budget covering either target, even without
the symmetry restriction and allowing a free zero denomination. -/
theorem prescribed_rate_proof {c : ℝ} (hc : 0 < c) (hce : c < Real.exp 1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (∃ d : ℕ, HasBasis k 2 d N ∧ Stamps k d N ∧ (c * d / k)^k ≤ (N : ℝ)) ∧
      (∀ d : ℕ, HasBasis k 1 (d+1) N ∨ Stamps k (d+1) N → (N : ℝ) ≤ (Real.exp 1 * d / k)^k) := by
  filter_upwards [absorb_loss hc hce 16384, counting_rate, eventually_ge_atTop 2]
    with k h h' hk
  obtain ⟨D,hD⟩ := eventually_atTop.mp h'
  have hu : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, HasBasis k 1 (d+1) N ∨ Stamps k (d+1) N →
      (N : ℝ) ≤ (Real.exp 1 * d / k)^k := by
    filter_upwards [eventually_gt_atTop ((D+k)^k)] with N hN
    intro d hd
    have hg : N ≤ (d+k).choose k := by
      rw [← show d+1+k-1 = d+k by omega]
      rcases hd with H | H
      · exact H.counting (by omega)
      exact (Nat.le_succ N).trans (H.cyclic.counting (by omega))
    apply hD d _ _ hg
    by_contra! hlt
    exact hN.not_ge ((hg.trans (Nat.choose_le_pow _ _)).trans (Nat.pow_le_pow_left (by omega) _))
  cases k with
  | zero => omega
  | succ k =>
    filter_upwards [prescribed_bound_proof (by omega : 0 < k),hu] with N H hU
    obtain ⟨d,hB,hS,he⟩ := H
    refine ⟨⟨d,hB,hS,h _ _ (he.trans ?_)⟩,hU⟩
    gcongr
    omega

end TruthMines.Results.CirculantBases
