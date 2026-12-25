module

public import TruthMines.Results.ProgressionColors.Spread

/-! # Squared norms and the increase at the active scale -/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors
open Finset Real
open scoped Classical

variable {p t : ℕ}

abbrev Vec (p t : ℕ) := Fin p × Fin t → ℝ

def sq (g : Vec p t) (i : Fin p) := ∑ j, g (i,j)^2
def mass (g : Vec p t) := ∑ j, g j ^ 2
def arg (v : Vec p t) (i : Fin p) := sq v i / (4*t^5:ℝ)
def rise (g : Vec p t) (i : Fin p) := sq g i / (2*t^5:ℝ)
def scores (s : Fin t) (v : Vec p t) (i : Fin p) := wave t (arg v i + shift s)

theorem chord (x y z g : Vec p t) (hy : ∀ i, y i = x i + g i)
    (hz : ∀ i, z i = y i + g i) (h : ∀ i, sq y i = sq z i) (i : Fin p) :
    arg x i = arg y i + rise g i := by
  have he : sq x i + sq z i = 2*sq y i + 2*sq g i := by
    unfold sq
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [hz,hy]; ring
  rw [← h i] at he
  unfold arg rise
  rw [show sq x i = sq y i + 2*sq g i by linarith]
  ring

lemma rise_bounds (ht : 0 < t) (g : Vec p t) (hg : ∀ j, g j ^ 2 ≤ (t:ℝ)^3)
    (i : Fin p) : 0 ≤ rise g i ∧ 2*t*rise g i ≤ 1 ∧ rise g i ≤ 1 := by
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have he : sq g i ≤ (t:ℝ)^4 := by
    have := sum_le_sum (s:=univ) (fun j _ => hg (i,j))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at this
    exact this.trans_eq (by ring)
  have hl : 0 ≤ rise g i := by unfold rise sq; positivity
  have hu : 2*t*rise g i ≤ 1 := by
    unfold rise; field_simp; exact he
  exact ⟨hl,hu,by nlinarith⟩

def modulus (p t : ℕ) := 100*(p*t)*t^4 + 1
abbrev Fine (p t : ℕ) := Fin t → Fin (modulus p t)
def fine (v : Vec p t) (i : Fin p) : Fine p t :=
  fun j => wrap _ (Nat.succ_pos _) ((t:ℝ)^4*v (i,j))

lemma fine_rise (ht : 2 ≤ t) (hp : 0 < p) (x y g : Vec p t)
    {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 3) (hd : ∀ i, y i = x i + c*g i)
    (hg : mass g ≤ 4*((p:ℝ)*t)) (i : Fin p) (he : fine x i = fine y i) :
    (2*t+1)*rise g i ≤ ((16:ℝ)*t^4)⁻¹ := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have pt : (1:ℝ) ≤ (p:ℝ)*t := by nlinarith
  have ht0 : (0:ℝ) < t := by linarith
  have hh (j : Fin t) : (t:ℝ)^8 * g (i,j)^2 ≤ 1 := by
    have ha : |(t:ℝ)^4*x (i,j) - t^4*y (i,j)| = (t:ℝ)^4*(c*|g (i,j)|) := by
      rw [hd,show (t:ℝ)^4*x (i,j) - t^4*(x (i,j)+c*g (i,j)) =
        -(t^4*(c*g (i,j))) by ring, abs_neg,abs_mul,abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^4),abs_of_pos (by linarith : 0 < c)]
    have hb : |(t:ℝ)^4*x (i,j) - t^4*y (i,j)| + 1 ≤ modulus p t := by
      rw [ha,modulus]; push_cast
      have hv : c*|g (i,j)| ≤ 100*((p:ℝ)*t) := by
        have h1 := mul_le_mul_of_nonneg_right hc' (abs_nonneg (g (i,j)))
        linarith [individual g hg (i,j)]
      linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (t:ℝ)^4)]
    have hf := floor_close (wrap_eq _ (congrFun he j) hb)
    rw [ha] at hf
    have hs : (t:ℝ)^4*|g (i,j)| ≤ 1 := by
      apply le_trans _ hf
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hc) (by positivity)
    have h2 := pow_le_pow_left₀ (by positivity) hs 2
    rw [mul_pow,sq_abs,←pow_mul,one_pow] at h2
    exact h2
  have he' : (t:ℝ)^8 * sq g i ≤ t := by
    unfold sq
    rw [mul_sum]
    simpa using sum_le_sum (s := univ) (fun j _ => hh j)
  have hhi : 8*(2*(t:ℝ)+1) ≤ (t:ℝ)^8 := by
    have h1 : (2:ℝ)^7 ≤ (t:ℝ)^7 := pow_le_pow_left₀ (by norm_num) ht' _
    nlinarith [mul_le_mul_of_nonneg_right h1 ht0.le]
  have hsq : 0 ≤ sq g i := by unfold sq; positivity
  unfold rise; field_simp
  nlinarith [mul_le_mul_of_nonneg_right hhi hsq]

lemma gain (ht : 2 ≤ t) (g : Vec p t) (s : Fin t) (x y : Vec p t)
    (he : ∀ i, arg x i = arg y i + rise g i)
    (hg : ∀ j, g j ^ 2 ≤ (t:ℝ)^3)
    (hlo : (p:ℝ)*t ≤ mass g)
    (hr : ∀ i, risk t (arg y i+shift s) → (2*t+1)*rise g i ≤ ((16:ℝ)*t^4)⁻¹) :
    (p:ℝ)*(4*((16:ℝ)*t^4)⁻¹) ≤ ∑ i, (scores s x i - scores s y i) := by
  have ht0 : 0 < t := by omega
  have hv (i) : rise g i - ((16:ℝ)*t^4)⁻¹ ≤ scores s x i - scores s y i := by
    obtain ⟨hl,hu,h1⟩ := rise_bounds ht0 g hg i
    unfold scores
    rw [he,add_right_comm]
    by_cases h : risk t (arg y i + shift s)
    · linarith [(wave_step t (arg y i + shift s) hl h1).1, hr i h]
    rw [wave_exact ht0 _ hl hu h]
    exact sub_le_self _ (by positivity)
  apply le_trans _ (sum_le_sum (fun i _ => hv i))
  unfold rise sq
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_div,
    ← Fintype.sum_prod_type (fun j => g j ^ 2)]
  unfold mass at hlo
  field_simp
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (Nat.cast_nonneg (α:=ℝ) t)]

lemma small_score (ht : 2 ≤ t) (g : Vec p t) (s : Fin t) (x y : Vec p t)
    (he : ∀ i, arg x i = arg y i + rise g i)
    (hg : ∀ j, g j ^ 2 ≤ (t:ℝ)^3) (i : Fin p)
    (hi : (2*t+1)*rise g i ≤ ((16:ℝ)*t^4)⁻¹) :
    scores s x i - scores s y i ≤ ((16:ℝ)*t^4)⁻¹ := by
  obtain ⟨hl,_,h1⟩ := rise_bounds (by omega) g hg i
  unfold scores
  rw [he,add_right_comm]
  apply (wave_step _ _ hl h1).2.trans
  nlinarith [Nat.cast_nonneg (α:=ℝ) t]

end TruthMines.Results.ProgressionColors
