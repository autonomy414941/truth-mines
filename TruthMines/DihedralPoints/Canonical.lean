import TruthMines.DihedralPoints.Full

/-!
# Uniqueness of the residual coefficient and root
-/

open scoped Classical

noncomputable section

namespace DihedralPoints

variable {k n a x b y : ℕ}

lemma residue_inj (ha : a = 0 ∨ k < a ∧ a < 2*k)
    (hb : b = 0 ∨ k < b ∧ b < 2*k) (he : a % k = b % k) : a = b := by
  rcases ha with rfl|ha <;> rcases hb with rfl|hb
  · rfl
  · rw [Nat.zero_mod,Nat.mod_eq_sub_mod hb.1.le,Nat.mod_eq_of_lt (by omega)] at he
    omega
  · rw [Nat.zero_mod,Nat.mod_eq_sub_mod ha.1.le,Nat.mod_eq_of_lt (by omega)] at he
    omega
  · rw [Nat.mod_eq_sub_mod ha.1.le,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod hb.1.le,Nat.mod_eq_of_lt (by omega)] at he
    omega

lemma residual_inj (hk : 0 < k) (ha : 0 < a) (hx : 0 < x) (hb : 0 < b) (hy : 0 < y)
    (hc : Residual k a) (hd : Residual k b) (he : a*x^k = b*y^k) : a = b ∧ x = y := by
  have hh : a = b := by
    apply Nat.eq_of_factorization_eq ha.ne' hb.ne'
    intro p
    have hu := congrArg (fun m => Nat.factorization m p % k) he
    simp only [Nat.factorization_mul ha.ne' (pow_ne_zero _ hx.ne'),
      Nat.factorization_mul hb.ne' (pow_ne_zero _ hy.ne'),Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.add_mul_mod_self_left] at hu
    exact residue_inj (hc p) (hd p) hu
  subst b
  exact ⟨rfl,(Nat.pow_left_inj hk.ne').mp (Nat.eq_of_mul_eq_mul_left ha he)⟩

lemma canonical_exists (k n : ℕ) :
    ∃ (a x : ℕ), 0 < a ∧ 0 < x ∧ Residual k a ∧
      (0 < k → 0 < n → Full k n → a*x^k = n) := by
  by_cases h : 0 < k ∧ 0 < n ∧ Full k n
  · obtain ⟨a,x,ha,hx,hb,hm⟩ := h.2.2.factor h.1 h.2.1
    exact ⟨a,x,ha,hx,hb,fun _ _ _ => hm⟩
  exact ⟨1,1,one_pos,one_pos,residual_one _,fun hk hn hh => (h ⟨hk,hn,hh⟩).elim⟩

def coeff (k n : ℕ) := (canonical_exists k n).choose
def root (k n : ℕ) := (canonical_exists k n).choose_spec.choose

lemma coeff_pos (k n : ℕ) : 0 < coeff k n :=
  (canonical_exists k n).choose_spec.choose_spec.1

lemma root_pos (k n : ℕ) : 0 < root k n :=
  (canonical_exists k n).choose_spec.choose_spec.2.1

lemma coeff_residual (k n : ℕ) : Residual k (coeff k n) :=
  (canonical_exists k n).choose_spec.choose_spec.2.2.1

lemma decompose (hk : 0 < k) (hn : 0 < n) (h : Full k n) :
    coeff k n * root k n ^ k = n :=
  (canonical_exists k n).choose_spec.choose_spec.2.2.2 hk hn h

lemma identify (hk : 0 < k) (ha : 0 < a) (hx : 0 < x) (hr : Residual k a) :
    coeff k (a*x^k) = a ∧ root k (a*x^k) = x :=
  residual_inj hk (coeff_pos ..) (root_pos ..) ha hx (coeff_residual _ _) hr
    (decompose hk (Nat.mul_pos ha (pow_pos hx _)) (hr.full ha x))

end DihedralPoints
