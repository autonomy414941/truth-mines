module

public import TruthMines.Results.SevenQuadratics.Residues

/-! Two estimates at the rational point, uniform over lower cutoffs. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {X q : ℕ} {f : I → ℤ → ℂ} {g h : ℤ → ℂ}

structure BoxInputs (X : ℕ) (f : I → ℤ → ℂ) (g h : ℤ → ℂ) : Prop where
  fst : ∀ i x, x ∈ interval X → ‖f i x‖ ≤ 1
  snd : ∀ x ∈ interval X, ‖g x‖ ≤ 1
  thd : ∀ x ∈ interval X, ‖h x‖ ≤ 1

/-- At least one input gives cancellation on every truncated residue class. -/
def Cancels (X : ℕ) (f : I → ℤ → ℂ) (g h : ℤ → ℂ) (δ : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (t : Pts ℤ) (p : Pts (ZMod q)),
    ‖weight (fun i ↦ residue X (f i) (t.1 i)) (residue X g t.2.1)
      (residue X h t.2.2) p‖ ≤ δ * (X:ℝ)^7

variable [NeZero q]

def rationalMass (Q : Form) (X : ℕ) (f : I → ℤ → ℂ) (g h : ℤ → ℂ)
    (q : ℕ) [NeZero q] (t : Pts ℤ) :=
  ∑ r ∈ numerators q, ‖rect X t (fun p ↦ wave r (Q.eval p) * weight f g h p)‖

lemma rational_cancel (Q : Form) {δ : ℝ} (hd : 0 ≤ δ) (hf : Cancels X f g h δ)
    (t : Pts ℤ) : rationalMass Q X f g h q t ≤ (q:ℝ)^8 * δ * (X:ℝ)^7 := by
  let D := δ * (X:ℝ)^7
  calc
    _ ≤ ∑ _r ∈ numerators q, (q:ℝ)^7 * D := by
      apply sum_le_sum
      intro r _
      rw [rational_rect,complete]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _p : Pts (ZMod q), D := by
          apply sum_le_sum
          intro p _
          rw [norm_mul,AddChar.norm_apply,one_mul]
          exact hf q t p
        _ = _ := by
          simp only [sum_const,card_univ,nsmul_eq_mul,Pts,V,I,Fintype.card_prod,
            Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
          ring
    _ ≤ (q:ℝ)*((q:ℝ)^7 * D) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (card_le_univ (numerators q)).trans_eq (ZMod.card q))
        (by unfold D; positivity)
    _ = _ := by unfold D; ring

lemma complete_dilate (Q : Form) (F : I → ZMod q → ℂ) (G H : ZMod q → ℂ)
    (D : ℝ) (hd : 0 < D) (v : ZMod q) :
    ‖complete Q F G H v‖ = D^7 * ‖complete Q (fun i x ↦ F i x / D)
      (fun x ↦ G x / D) (fun x ↦ H x / D) v‖ := by
  have he : complete Q F G H v = (D:ℂ)^7 * complete Q (fun i x ↦ F i x / D)
      (fun x ↦ G x / D) (fun x ↦ H x / D) v := by
    rw [complete,complete,mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    have hD : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [prod_div_distrib,prod_const,card_univ,show Fintype.card I = 5 by rfl]
    field_simp
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]

def RationalBound (Q : Form) (η C : ℝ) : Prop :=
  ∀ {X q : ℕ} [NeZero q], q ≤ X → ∀ {f : I → ℤ → ℂ} {g h : ℤ → ℂ},
    BoxInputs X f g h → ∀ t, rationalMass Q X f g h q t ≤
      C / (q:ℝ)^(1+η) * (X:ℝ)^7

omit [NeZero q] in
lemma rational_saving (Q : Form) (hQ : Q.Generic) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ RationalBound Q η C := by
  obtain ⟨η,hη,C,hC,h⟩ := complete_power_saving Q hQ
  refine ⟨η,hη,2^7*C,by positivity,?_⟩
  intro X q hq hX f g k hf t
  let D := 2*(X:ℝ)/q
  have hqr := qpos q
  have hxr : 0 < (X:ℝ) := by exact_mod_cast (NeZero.pos q).trans_le hX
  have hd : 0 < D := by unfold D; positivity
  have hnorm {u : ℤ → ℂ} (hu : ∀ x ∈ interval X, ‖u x‖ ≤ 1) (t : ℤ) (v : ZMod q) :
      ‖residue X u t v / (D:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,div_le_one hd]
    exact residue_bound hX hu t v
  have hpow := h q (fun i x ↦ residue X (f i) (t.1 i) x / D)
    (fun x ↦ residue X g t.2.1 x / D) (fun x ↦ residue X k t.2.2 x / D)
    (fun i ↦ hnorm (hf.fst i) _) (hnorm hf.snd _) (hnorm hf.thd _)
  rw [rationalMass]
  simp_rw [rational_rect, complete_dilate Q (fun i ↦ residue X (f i) (t.1 i))
    (residue X g t.2.1) (residue X k t.2.2) D hd]
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' (Real.rpow_pos_of_pos hqr _)).mpr hpow) (pow_nonneg hd.le 7)) ?_
  rw [Real.rpow_add hqr,Real.rpow_one]
  unfold D
  exact le_of_eq (by field_simp)

end TruthMines.Results.SevenQuadratics
