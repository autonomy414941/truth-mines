module

public import TruthMines.Results.ProgressionColors.Selector

/-! # The real-score selector with explicit dimensions and list lengths -/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors.Selector

open Real Finset

variable {p M a b s u t j : ℕ}

def Scores (p a b : ℕ) (ε : ℝ) : Prop :=
  ∃ (L : (Fin p → ℝ) → Fin a → Fin p) (R : (Fin p → ℝ) → Fin b → Fin p),
    ∀ x y : Fin p → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) →
      (p:ℝ) * (4*ε) ≤ ∑ i, (y i - x i) →
      (∀ i, y (L x i) - x (L x i) ≤ ε) →
      (∀ i, y (R y i) - x (R y i) ≤ ε) → False

def grid (M : ℕ) (x : Fin p → ℝ) : Word p M :=
  fun i => ⟨min M ⌊(M:ℝ) * x i⌋₊,Nat.lt_succ_iff.mpr (min_le_left _ _)⟩

lemma grid_bound (M : ℕ) (x : Fin p → ℝ) (i : Fin p) (hx : 0 ≤ x i ∧ x i ≤ 1) :
    ((grid M x i).val : ℝ) ≤ M * x i ∧ M * x i < ((grid M x i).val : ℝ) + 1 := by
  have h : (M:ℝ)*x i ≤ M := mul_le_of_le_one_right (by positivity) hx.2
  simp only [grid, min_eq_right (Nat.floor_le_of_le h)]
  exact ⟨Nat.floor_le (mul_nonneg (by positivity) hx.1), Nat.lt_floor_add_one _⟩

lemma grid_close {x y : Fin p → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (i : Fin p) [NeZero M] (h : y i - x i ≤ (M:ℝ)⁻¹) :
    (grid M y i).val ≤ (grid M x i).val + 1 := by
  have hm : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  rw [← one_div,le_div_iff₀ hm] at h
  have hh : ((grid M y i).val : ℝ) < (grid M x i).val + 2 := by
    linarith [(grid_bound M x i (hx i)).2, (grid_bound M y i (hy i)).1]
  have h' : (grid M y i).val < (grid M x i).val + 2 := by exact_mod_cast hh
  omega

lemma of_error [NeZero p] [NeZero M] (ha : 32*M*s ≤ a) (hb : 32*M*u ≤ b)
    (hs : 1 ≤ s) (hu : 1 ≤ u)
    (hc : (((M+1:ℕ)^p:ℕ):ℝ) *
      (exp (-((2:ℝ)^s)) + exp (-((2:ℝ)^u)) + exp (-(s:ℝ)*u)) < 1) :
    Scores p a b (M:ℝ)⁻¹ := by
  obtain ⟨L,R,h⟩ := select ha hb hs hu hc
  refine ⟨fun x => L (grid M x),fun y => R (grid M y),fun x y hx hy hg hl hr =>
    h _ _ ?_ (fun i => grid_close hx hy _ (hl i)) (fun i => grid_close hx hy _ (hr i))⟩
  have hm : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have h' : (p:ℝ)*4 ≤ (M:ℝ)*∑ i, (y i - x i) := by
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hm, mul_comm _ (M:ℝ)] at hg
    exact hg
  have hi (i : Fin p) : (M:ℝ)*(y i-x i) ≤
      ((grid M y i).val:ℝ)+1-((grid M x i).val:ℝ) := by
    linarith [(grid_bound M x i (hx i)).1, (grid_bound M y i (hy i)).2]
  rw [mul_sum] at h'
  have ht := h'.trans (sum_le_sum (fun i _ => hi i))
  rw [sum_sub_distrib, sum_add_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  unfold total
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) p]

lemma error (hcard : (M+1)^p ≤ 2^(s*u-4)) (h4 : 4 ≤ s*u)
    (h1 : s*u ≤ 2^s) (h2 : s*u ≤ 2^u) :
    (((M+1:ℕ)^p:ℕ):ℝ) *
      (exp (-((2:ℝ)^s)) + exp (-((2:ℝ)^u)) + exp (-(s:ℝ)*u)) < 1 := by
  have h' : (((M+1:ℕ)^p:ℕ):ℝ) ≤ exp ((s:ℝ)*u-4) := by
    have hh := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) (s*u-4)
    rw [← exp_nat_mul,mul_one,Nat.cast_sub h4,Nat.cast_mul] at hh
    exact le_trans (b:=(2:ℝ)^(s*u-4)) (by exact_mod_cast hcard) (by simpa using hh)
  have he (v : ℝ) (hv : (s:ℝ)*u ≤ v) :
      (((M+1:ℕ)^p:ℕ):ℝ)*exp (-v) < 1/3 := by
    apply (mul_le_mul_of_nonneg_right h' (exp_pos _).le).trans_lt
    rw [← exp_add]
    refine (exp_le_exp.mpr (show (s:ℝ)*u-4 + -v ≤ -4 by linarith)).trans_lt ?_
    rw [exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [add_one_le_exp 4])
  rw [neg_mul,mul_add,mul_add]
  linarith [he (2^s) (by exact_mod_cast h1),he (2^u) (by exact_mod_cast h2),he _ le_rfl]

/-- The two applications use different powers for the two sampling budgets
and the inverse resolution. Their product estimate is the same. -/
theorem power_lists {r v d : ℕ} (hj : 1 ≤ j) (ht : t = 4^j)
    (hr : 1 ≤ r) (hv : r+v ≤ 21) (hd : d ≤ 4) :
    Scores (10^8*t^(r+v)) (32*(16*t^d)*(10^4*t^r))
      (32*(16*t^d)*(10^6*j*t^v)) ((16:ℝ)*t^d)⁻¹ := by
  let M := 16*t^d
  let p := 10^8*t^(r+v)
  let s := 10^4*t^r
  let u := 10^6*j*t^v
  have ht1 : 1 ≤ t := ht.symm ▸ (one_le_pow₀ (by decide) : 1 ≤ (4:ℕ)^j)
  have hjt : j ≤ t := by rw [ht]; exact (Nat.lt_two_pow_self (n:=j)).le.trans (Nat.pow_le_pow_left (by decide) _)
  have hs : 40+44*j ≤ s := by
    have h := Nat.pow_le_pow_right (n:=t) ht1 hr
    rw [pow_one] at h
    unfold s; omega
  have hu : 40+44*j ≤ u := by
    have h : 10^6*j ≤ u := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hsu : s*u = 10^10*j*t^(r+v) := by unfold s u; rw [pow_add]; ring
  have hbig : s*u ≤ 2^(40+44*j) := by
    rw [hsu]
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht1 hv)).trans
    calc
      _ ≤ 2^40*t*t^21 := by exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) hjt)
      _ = 2^(40+44*j) := by
        rw [ht, show (4:ℕ)=2^2 by decide, ←pow_mul, ←pow_mul,←pow_add,←pow_add]
        congr 1; omega
  have hword : M+1 ≤ 2^(13*j) := by
    have hm : M+1 ≤ 2^5*t^4 := by
      have h := one_le_pow₀ ht1 (n:=4)
      have h' := Nat.pow_le_pow_right ht1 hd
      unfold M; norm_num; omega
    apply hm.trans
    rw [ht,show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsize : 13*j*p + 4 ≤ s*u := by
    rw [hsu]; unfold p
    have hp : 1 ≤ j*t^(r+v) := one_le_mul_of_one_le_of_one_le hj (one_le_pow₀ ht1)
    rw [show 13*j*(10^8*t^(r+v)) = 1300000000*(j*t^(r+v)) by ring,
      show 10^10*j*t^(r+v) = 10000000000*(j*t^(r+v)) by ring]
    omega
  have hcard : (M+1)^p ≤ 2^(s*u-4) := by
    apply (Nat.pow_le_pow_left hword p).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let : NeZero p := ⟨by unfold p; positivity⟩
  let : NeZero M := ⟨by unfold M; positivity⟩
  have he := error hcard (by omega) (hbig.trans (Nat.pow_le_pow_right (by decide) hs))
    (hbig.trans (Nat.pow_le_pow_right (by decide) hu))
  have hf := of_error (a:=32*M*s) (b:=32*M*u) le_rfl le_rfl (by omega) (by omega) he
  simpa only [M,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hf

/-- At the scales in the construction the long list has order p/t
and the short one has order t^9 log t. -/
theorem at_scale (hj : 1 ≤ j) (ht : t = 4^j) :
    Scores (10^8*t^21) (32*(16*t^4)*(10^4*t^16))
      (32*(16*t^4)*(10^6*j*t^5)) ((16:ℝ)*t^4)⁻¹ := by
  exact power_lists (r:=16) (v:=5) (d:=4) hj ht (by decide) (by decide) (by decide)

end TruthMines.Results.ProgressionColors.Selector
