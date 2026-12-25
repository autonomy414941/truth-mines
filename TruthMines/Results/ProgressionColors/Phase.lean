module

public import TruthMines.Results.ProgressionColors.ScoreLists

/-! # A common shift chosen at the inner vertex

At most one of t shifts puts a given argument in the final interval.
The score has slope one except for a short descending segment there.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {t p : ℕ}

def shift (i : Fin t) : ℝ := (i.val:ℝ) / t

def risk (t : ℕ) (x : ℝ) : Prop := 1 - (t:ℝ)⁻¹ ≤ Int.fract x

private lemma unique_risk {x : ℝ} {a b : Fin t}
    (ha : risk t (x+shift a)) (hb : risk t (x+shift b)) : a = b := by
  have ht : (0:ℝ) < t := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  let d : ℤ := a.val - (b.val:ℤ) - (t:ℤ)*(⌊x+shift a⌋ - ⌊x+shift b⌋)
  have he : (d:ℝ) = (t:ℝ)*Int.fract (x+shift a) - t*Int.fract (x+shift b) := by
    unfold d Int.fract shift
    push_cast
    field_simp
    ring
  have h (c : Fin t) (h : risk t (x+shift c)) :
      (t:ℝ)-1 ≤ t*Int.fract (x+shift c) ∧ t*Int.fract (x+shift c) < t := by
    have := mul_le_mul_of_nonneg_left h ht.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ ht.ne'] at this
    exact ⟨this,mul_lt_of_lt_one_right ht (Int.fract_lt_one _)⟩
  have hd1 : (-1:ℝ) < d := by linarith [h a ha,h b hb]
  have hd2 : (d:ℝ) < 1 := by linarith [h a ha,h b hb]
  have h₁ : (-1:ℤ) < d := by exact_mod_cast hd1
  have h₂ : d < 1 := by exact_mod_cast hd2
  have heq : d = 0 := by omega
  have hdvd : (t:ℤ) ∣ (a.val:ℤ)-b.val :=
    ⟨_, sub_eq_zero.mp heq⟩
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
  omega

theorem choose_shift (ht : 0 < t) (x : ι → ℝ) :
    ∃ a : Fin t, t * #{i | risk t (x i + shift a)} ≤ Fintype.card ι := by
  have h (i : ι) : #{a : Fin t | risk t (x i+shift a)} ≤ 1 :=
    card_le_one.mpr (fun _ ha _ hb => unique_risk (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have hsum : ∑ a : Fin t, #{i | risk t (x i + shift a)} ≤ Fintype.card ι := by
    simp_rw [card_filter]
    rw [sum_comm]
    simpa only [←card_filter, sum_const,card_univ, smul_eq_mul, mul_one]
      using sum_le_sum (s:=univ) (fun i _ => h i)
  by_contra! hbad
  have : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  have hlt := sum_lt_sum_of_nonempty univ_nonempty (fun a _ => hbad a)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hlt
  exact hlt.not_ge (Nat.mul_le_mul_left _ hsum)

def wave (t : ℕ) (x : ℝ) : ℝ :=
  min (Int.fract x) (2*t*(1-Int.fract x))

lemma wave_range (t : ℕ) (x : ℝ) : 0 ≤ wave t x ∧ wave t x ≤ 1 :=
  ⟨le_min (Int.fract_nonneg _) (mul_nonneg (by positivity)
    (sub_nonneg.mpr (Int.fract_lt_one _).le)),
    (min_le_left _ _).trans (Int.fract_lt_one _).le⟩

private lemma frac_cases (x : ℝ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Int.fract (x+v) = Int.fract x+v ∨
    (1 ≤ Int.fract x+v ∧ Int.fract (x+v) = Int.fract x+v-1) := by
  rw [add_comm x v,← Int.fract_add_fract,add_comm v]
  rcases lt_or_ge (Int.fract x+v) 1 with h|h
  · exact Or.inl (Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg _) hv,h⟩)
  · refine Or.inr ⟨h,?_⟩
    unfold Int.fract
    have hf : ⌊Int.fract x+v⌋ = 1 :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith [Int.fract_lt_one x])
    unfold Int.fract at hf
    rw [hf,Int.cast_one]

lemma wave_step (t : ℕ) (x : ℝ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    -(2*(t:ℝ))*v ≤ wave t (x+v)-wave t x ∧ wave t (x+v)-wave t x ≤ v := by
  have htv : 0 ≤ (2*(t:ℝ))*v := by positivity
  rcases frac_cases x hv hv' with h|⟨h,h'⟩
  · unfold wave
    rw [h]
    have h1 := min_le_left (Int.fract x) (2*t*(1-Int.fract x))
    have h2 := min_le_right (Int.fract x) (2*t*(1-Int.fract x))
    have h3 := min_le_left (Int.fract x + v) (2*t*(1-(Int.fract x + v)))
    have h4 := min_le_right (Int.fract x + v) (2*t*(1-(Int.fract x + v)))
    constructor
    · rw [le_sub_iff_add_le]; apply le_min <;> linarith
    · rw [sub_le_iff_le_add]
      rcases le_total (Int.fract x) (2*t*(1-Int.fract x)) with h|h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  · have h1 : wave t x ≤ 2*t*(1-Int.fract x) := min_le_right _ _
    have h2 : wave t (x+v) ≤ Int.fract (x+v) := min_le_left _ _
    constructor
    · linarith [(wave_range t (x+v)).1,
        mul_le_mul_of_nonneg_left (show 1-Int.fract x ≤ v by linarith)
          (by positivity : 0 ≤ 2*(t:ℝ))]
    · linarith [Int.fract_lt_one x,(wave_range t x).1]

lemma wave_exact (ht : 0 < t) (x : ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hu : 2*t*v ≤ 1) (h : ¬risk t x) : wave t (x+v)-wave t x = v := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) ht'
  rw [mul_sub,mul_one,mul_inv_cancel₀ ht'.ne'] at hh
  have h1 : Int.fract x+v < 1 := by
    apply lt_of_mul_lt_mul_left _ ht'.le
    linarith
  have h2 : Int.fract (x+v) = Int.fract x+v := by
    rw [add_comm x v,← Int.fract_add_fract,add_comm v]
    exact Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg _) hv,h1⟩
  have h3 : Int.fract x + v ≤ 2*t*(1-(Int.fract x+v)) := by linarith
  have h4 : Int.fract x ≤ 2*t*(1-Int.fract x) := by linarith [Int.fract_lt_one x]
  unfold wave
  rw [h2,min_eq_left h3,min_eq_left h4,add_sub_cancel_left]

end TruthMines.Results.ProgressionColors
