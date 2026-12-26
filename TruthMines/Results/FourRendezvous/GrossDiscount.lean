module

public import TruthMines.Results.FourRendezvous.PriceControl

/-!
# A single horizon for the cover estimates

When both kinds of prefix have length at most `s`, discount increments
at rate `1/(2s)`. Each iteration sacrifices `s` letters of horizon and
halves the variable part of the bound.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
namespace TruthMines.Results.FourRendezvous.Cover

variable {α : Type*} {s : ℕ}

private noncomputable def q (s : ℕ) : ℝ := 1 + 1/(2*(s:ℝ))

private lemma q_one (s : ℕ) : 1 ≤ q s := by simp [q]

private lemma q_small (hs : 0 < s) : q s ^ s ≤ 2 := by
  apply modest_power (by positivity)
  field_simp
  norm_num

private lemma accumulate (hs : 0 < s) (G : List α → ℝ) (h0 : G [] = 0)
    (H : ℕ) (R : ℝ)
    (step : ∀ w : List α, w.length < H → ∀ a : α,
      2 * (s : ℝ) * (G (a :: w) - G w) ≤ R * q s ^ w.length)
    (w : List α) (hw : w.length ≤ H) :
    G w ≤ R * (q s ^ w.length - 1) := by
  induction w with
  | nil => simp [h0]
  | cons a w ih =>
    rw [List.length_cons] at hw ⊢
    have h := step w hw a
    have hd : G (a :: w) - G w ≤ R * q s ^ w.length / (2 * s : ℝ) := by
      rwa [le_div_iff₀ (by positivity), mul_comm]
    calc
      G (a :: w) = G w + (G (a :: w) - G w) := by ring
      _ ≤ _ := add_le_add (ih (by omega)) hd
      _ = _ := by rw [pow_succ]; unfold q; ring

private lemma absorb {s D b n Y X : ℝ} (hs : 0 < s) (hd : 0 < D)
    (_hn : 0 ≤ n) (hb : 32*s ≤ b) (hp : 32*s*n ≤ D*b)
    (hy : 1 ≤ Y) (hx : D*b*X ≤ 3*(D+n*(4*Y))) : 2*s*X ≤ Y := by
  have hb' : 0 < b := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hb hd.le
  have h₂ := mul_le_mul_of_nonneg_left hy (show 0 ≤ D*b by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hp (show 0 ≤ Y by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < D*b by positivity)
  linarith only [mul_le_mul_of_nonneg_left hx hs.le,h₁,h₂,h₃,
    mul_nonneg hd.le hb'.le]

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {L : ℝ} {D b h l W k : ℕ} {u v : Q → List α} {c : Charges Q L}

lemma Control.discount (C : Control A c W b D D h l u v) (B : Book L c.cost)
    (hs : 0 < s) (hl : l ≤ h) (hh : h ≤ s) (hd : 0 < D)
    (hb : 32*s ≤ b) (hp : 32*s*Fintype.card Q ≤ D*b)
    (hw : (k+1)*s ≤ W) (hk : 12*(s:ℝ)*L ≤ 2^k)
    (w : List α) (hlenw : w.length ≤ s) : B.gross A w ≤ 2 := by
  have hq := q_one s
  have hq' := q_small hs
  have all (j : ℕ) (hj : j ≤ k) :
      ∀ r : List α, r.length ≤ (j+1)*s →
        B.gross A r ≤ (1+2^j)*(q s ^ r.length - 1) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      apply accumulate hs _ (B.gross_nil A)
      intro r _ a
      refine le_trans (mul_le_mul_of_nonneg_left (B.crude A a r) (by positivity)) ?_
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (n := r.length) hq))
      linarith only [hk]
    | of_succ j hj ih =>
      apply accumulate hs _ (B.gross_nil A)
      intro r hr a
      have hlen : r.length + h ≤ (j+1+1)*s := by rw [Nat.add_mul,one_mul]; omega
      have hlu := hlen.trans ((Nat.mul_le_mul_right _ (Nat.succ_le_succ hj)).trans hw)
      have hr' : 1 ≤ (1+2^j) * q s ^ r.length := one_le_mul_of_one_le_of_one_le
        (by simp) (one_le_pow₀ hq)
      refine absorb (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr hd)
        (Nat.cast_nonneg (Fintype.card Q)) (by exact_mod_cast hb) (by exact_mod_cast hp)
        hr' (C.step B a hl rfl hlu ?_)
      intro t ht
      have hpow : q s ^ t.length ≤ q s ^ r.length * 2 := by
        refine (pow_le_pow_right₀ hq (show t.length ≤ r.length+s by omega)).trans ?_
        rw [pow_add]
        exact mul_le_mul_of_nonneg_left hq' (zero_le_one.trans (one_le_pow₀ hq))
      refine (ih t (ht.trans hlen)).trans ?_
      have h₁ : (1 + 2^(j+1) : ℝ) ≤ 2*(1+2^j) := by rw [pow_succ]; linarith
      have ht' := one_le_pow₀ (n := t.length) hq
      exact (mul_le_mul h₁ ((sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)).trans hpow)
        (by linarith) (by positivity)).trans_eq (by ring)
  have ha := all 0 (Nat.zero_le _) w (by simpa using hlenw)
  have hpow := (pow_le_pow_right₀ hq hlenw).trans hq'
  norm_num at ha
  linarith only [ha,hpow]

end TruthMines.Results.FourRendezvous.Cover
