module

public import TruthMines.Results.ProgressionColors.Packing

/-! # A cheap bound for the largest coordinate at one active scale -/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors
open Finset Real
open scoped Classical

variable {ι : Type} [Fintype ι] {p t : ℕ}

private lemma far_count (g : ι → ℝ) (ht : 0 < t)
    (hg : ∑ i, g i ^ 2 ≤ 4*((p:ℝ)*t)) :
    #{i | √(t:ℝ)/2 < |g i|} ≤ 16*p := by
  let S := univ.filter (fun i => √(t:ℝ)/2 < |g i|)
  have hh : ∑ _i ∈ S, (t:ℝ)/4 ≤ 4*((p:ℝ)*t) := by
    refine le_trans (sum_le_sum (g:=fun i => g i ^ 2) ?_)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hg)
    intro i hi
    have h := pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2.le 2
    rw [sq_abs,div_pow,sq_sqrt (by positivity)] at h
    linarith
  rw [sum_const,nsmul_eq_mul] at hh
  have he : (S.card:ℝ) ≤ 16*p := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<t by exact_mod_cast ht)
    linarith
  exact_mod_cast he

lemma individual (g : ι → ℝ) (hg : ∑ i, g i ^ 2 ≤ 4*((p:ℝ)*t)) (i : ι) :
    |g i| ≤ 4*((p:ℝ)*t)+1 := by
  have he := (single_le_sum (f:=fun i => g i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hg
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (g i - 1),sq_nonneg (g i + 1)]

def width (t : ℕ) := (t:ℝ)*√(t:ℝ)
def offset (t : ℕ) := 1/(2*(t:ℝ))

private theorem aligned {x d : ℝ} (_ht : 0 < t) (hx : ¬risk t x)
    (hd : |d| ≤ offset t) : ⌊x + offset t⌋ = ⌊x + d + offset t⌋ := by
  have h := lt_of_not_ge hx
  unfold Int.fract at h
  have h1 := Int.floor_le x
  have h2 : (t:ℝ)⁻¹ = 2*offset t := by unfold offset; ring
  have h3 := abs_le.mp hd
  have h4 : 0 ≤ offset t := by unfold offset; positivity
  have hx1 : ⌊x+offset t⌋ = ⌊x⌋ := by rw [Int.floor_eq_iff]; constructor <;> linarith
  rw [hx1,eq_comm,Int.floor_eq_iff]; constructor <;> linarith

abbrev SpreadTag (p t : ℕ) := Fin t × Packed (p*t) (10*(p*t)) (17*p)

/-- The selected shift and *all* the bin indices agree. This form also
works on an array with several offsets per coordinate. -/
theorem spread_floor [Nonempty ι] (ht : 0 < t) (hn : Fintype.card ι = p*t) :
    ∃ c : (ι → ℝ) → SpreadTag p t, ∀ x g : ι → ℝ,
      ∑ i, g i ^ 2 ≤ 4*((p:ℝ)*t) → c x = c (x+g) → ∀ i,
      ⌊x i/width t + shift (c x).1 + offset t⌋ =
        ⌊(x+g) i/width t + shift (c x).1 + offset t⌋ := by
  have hn1 := Fintype.card_pos (α:=ι)
  rw [hn] at hn1
  let M := 10*(p*t)
  have hM : 0 < M := by unfold M; omega
  have he : ∃ c : (ι → Fin M) → Packed (p*t) M (17*p),
      ∀ x y, c x = c y → #{i | x i ≠ y i} ≤ 17*p → x = y := by
    rw [← hn]
    exact close_code _ hM
  obtain ⟨code,hcode⟩ := he
  choose a ha using fun x : ι → ℝ => choose_shift ht (fun i => x i/width t)
  let bin (s : Fin t) (x : ι → ℝ) (i : ι) := x i/width t + shift s + offset t
  let w (s : Fin t) (x : ι → ℝ) (i : ι) := wrap _ hM (bin s x i)
  refine ⟨fun x => (a x, code (w (a x) x)), fun x g hg hc i => ?_⟩
  have ea : a x = a (x+g) := congrArg Prod.fst hc
  have ew : code (w (a x) x) = code (w (a (x+g)) (x+g)) := congrArg Prod.snd hc
  rw [← ea] at ew
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hw : 1 ≤ width t := one_le_mul_of_one_le_of_one_le ht1
    (by simpa using sqrt_le_sqrt ht1)
  have hw' : 0 < width t := by linarith
  have ht0 : (0:ℝ) < t := by linarith
  have step (j) : bin (a x) (x+g) j = bin (a x) x j + g j/width t := by
    simp only [bin,Pi.add_apply,add_div]; ring
  have near (j) (h : |g j| ≤ √(t:ℝ)/2) (h' : ¬risk t (x j/width t+shift (a x))) :
      w (a x) x j = w (a x) (x+g) j := by
    have hd : |g j/width t| ≤ offset t := by
      rw [abs_div,abs_of_pos hw',div_le_iff₀ hw']
      unfold offset width
      field_simp
      linarith
    have hh := aligned ht h' hd
    apply Fin.ext
    simp only [w,wrap]
    rw [step, show bin (a x) x j + g j/width t =
      x j/width t+shift (a x)+g j/width t+offset t by unfold bin; ring,←hh]
  have hb : #{j | w (a x) x j ≠ w (a x) (x+g) j} ≤ 17*p := by
    have hr : #{j | risk t (x j/width t+shift (a x))} ≤ p := by
      apply Nat.le_of_mul_le_mul_left _ ht
      simpa only [hn,mul_comm t p] using ha x
    refine (card_le_card ?_).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (far_count g ht hg) hr).trans (by omega)))
    intro j hj
    rw [mem_union]
    by_cases h : √(t:ℝ)/2 < |g j|
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,by_contra fun h' =>
      (mem_filter.mp hj).2 (near j (le_of_not_gt h) h')⟩)
  have eq := congrFun (hcode _ _ ew hb) i
  have hdist : |bin (a x) x i - bin (a x) (x+g) i| = |g i|/width t := by
    rw [step,sub_add_cancel_left,abs_neg,abs_div,abs_of_pos hw']
  have hm : |bin (a x) x i - bin (a x) (x+g) i| + 1 ≤ M := by
    rw [hdist]
    have hn' : (1:ℝ) ≤ (p:ℝ)*t := by exact_mod_cast hn1
    unfold M; push_cast
    linarith [(div_le_self (abs_nonneg (g i)) hw).trans (individual g hg i)]
  exact wrap_eq hM eq hm

theorem spread [Nonempty ι] (ht : 0 < t) (hn : Fintype.card ι = p*t) :
    ∃ c : (ι → ℝ) → SpreadTag p t, ∀ x g : ι → ℝ,
      ∑ i, g i ^ 2 ≤ 4*((p:ℝ)*t) → c x = c (x+g) → ∀ i, g i ^ 2 ≤ (t:ℝ)^3 := by
  obtain ⟨c,hc⟩ := spread_floor (ι:=ι) ht hn
  refine ⟨c,fun x g hg he i => ?_⟩
  have h := floor_close (hc x g hg he i)
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hw : 0 < width t := by unfold width; positivity
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← sub_div,Pi.add_apply,
    sub_add_cancel_left,abs_div,abs_neg,abs_of_pos hw,div_le_iff₀ hw,one_mul] at h
  have h := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,width,mul_pow,Real.sq_sqrt (Nat.cast_nonneg t),←pow_succ] at h
  exact h

end TruthMines.Results.ProgressionColors
