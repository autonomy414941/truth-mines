module

public import TruthMines.Results.FourRendezvous.PriceControl

/-!
# Two prefix lengths in the preliminary cover

The pair charges may need long prefixes. To pay the joint charge
we need only double markers, of length at most `n`. We first iterate
on this shorter scale to bound the initial joint charge. We can
then bound the entire long interval using its growth from time zero.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
namespace TruthMines.Results.FourRendezvous.Cover

namespace TwoHorizons

variable {α : Type*}

private lemma sum_steps (G : List α → ℝ) (hz : G [] = 0)
    {t : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : (t:ℝ) ≤ a)
    (step : ∀ (w : List α), w.length < t → ∀ x : α, a*(G (x::w) - G w) ≤ b)
    (w : List α) (hw : w.length ≤ t) : G w ≤ b := by
  have he : a*G w ≤ w.length*b := by
    induction w with
    | nil => simp [hz]
    | cons x w ih =>
      rw [List.length_cons] at hw ⊢
      push_cast
      linarith only [ih (by omega),step w hw x]
  exact le_of_mul_le_mul_left (he.trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hw).trans ht) hb)) ha

section Scalar
variable {N n R U X Y V : ℝ}

private lemma pair_rate (hN : 2^60 ≤ N) (hn : n ≤ N^32) (hr : 0 ≤ R)
    (hu : U*N^29 = 1+R) (hx : N^31*N^62*X ≤ 2*(N^31+n*R)) :
    N^32*X ≤ 2*U := by
  have h₁ : 1 ≤ N := by linarith
  have h₂ : N^31 ≤ N^32 := pow_le_pow_right₀ h₁ (by decide)
  have h₀ : 0 < N := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < N^61 by positivity)
  linarith only [h₂,mul_le_mul_of_nonneg_right hn hr,hx,
    congrArg (fun z => z*N^32) hu]

private lemma short_rate (hN : 2^60 ≤ N) (hn : n ≤ N^32) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hx : N^32*X ≤ 2*U) (hy : N^4*N^62*Y ≤ N^4+n*(1+128*U+V*N)) :
    30*N^32*(X+Y) ≤ 1+128*U+V := by
  have h₁ : 1 ≤ N := by linarith
  have h₀ : 0 < N := by linarith
  have h₂ : N^4 ≤ N^32 := pow_le_pow_right₀ h₁ (by decide)
  have he : N^34*Y ≤ 2+128*U+V*N := by
    apply le_of_mul_le_mul_left _ (show 0 < N^32 by positivity)
    linarith only [h₂,hy,mul_le_mul_of_nonneg_right hn
      (show 0 ≤ 1+128*U+V*N by positivity)]
  have large : 4000 ≤ N^2 := by nlinarith
  have large' : 30*N ≤ N^2 := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < N^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg N),he,large,hu,
    mul_le_mul_of_nonneg_right large hu,mul_le_mul_of_nonneg_right large' hv]

private lemma long_rate (hN : 2^60 ≤ N) (hn : n ≤ N^32) (hu : 0 ≤ U)
    (hx : N^32*X ≤ 2*U) (hy : N^62*Y ≤ 2*(1+n*(1+129*U))) :
    2^31*N^57*(X+Y) ≤ N^30+U*N^28/2 := by
  have h₁ : 1 ≤ N := by linarith
  have h₀ : 0 < N := by linarith
  have h₂ := one_le_pow₀ (n := 32) h₁
  have h₃ : N^30 ≤ N^32 := pow_le_pow_right₀ h₁ (by decide)
  have h₄ : 2^45*N^32 ≤ N^33 := by
    rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₅ : N^33 ≤ N^35 := pow_le_pow_right₀ h₁ (by decide)
  apply le_of_mul_le_mul_left _ (show 0 < N^5 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ N^30 by positivity),hy,
    mul_le_mul_of_nonneg_right hn (show 0 ≤ 1+129*U by positivity),h₂,
    mul_le_mul_of_nonneg_right h₃ hu,h₄,h₅,mul_le_mul_of_nonneg_right h₄ hu,
    mul_nonneg (show 0 ≤ N^32 by positivity) hu]

end Scalar

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {L : ℝ} {N H W : ℕ} {u v : Q → List α} {c : Charges Q L}
    (C : Control A c W (N^62) (N^31) (N^4) H (Fintype.card Q) u v) (B : Book L c.cost)

include C
private lemma short (hN : 2^60 ≤ N) (hn : Fintype.card Q ≤ N^32)
    (hH : 30*Fintype.card Q ≤ H) (hw : 2*H ≤ W)
    {R U : ℝ} (hr : 0 ≤ R) (hu : 0 ≤ U) (he : U*(N:ℝ)^29 = 1+R)
    (bound : ∀ w : List α, w.length ≤ 2*H → B.gross A w ≤ R)
    (w : List α) (hl : w.length ≤ Fintype.card Q) :
    B.gross A w ≤ 1+129*U := by
  have h₀ : 0 < N := by omega
  have hn' : (Fintype.card Q:ℝ) ≤ (N:ℝ)^32 := by exact_mod_cast hn
  have hN' : (2:ℝ)^60 ≤ N := by exact_mod_cast hN
  have all (j : ℕ) (hj : j ≤ 29) :
      ∀ w : List α, w.length ≤ (j+1)*Fintype.card Q →
        B.gross A w ≤ 1+128*U+U*(N:ℝ)^j := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro r hr'
      exact (bound r (by omega)).trans (by linarith only [he,hu])
    | of_succ j hj ih =>
      have hlen : (j+1)*Fintype.card Q ≤ 30*Fintype.card Q :=
        Nat.mul_le_mul_right _ (by omega)
      apply sum_steps _ (B.gross_nil A) (a := 30*(N:ℝ)^32) (by positivity) (by positivity)
        (by exact_mod_cast hlen.trans (Nat.mul_le_mul_left 30 hn))
      intro r hr' a
      have hp := C.pair_step B a (w := r) (M := R) (by omega) (fun t ht => bound t (by omega))
      have hg := C.third_step B a (w := r) (M := 1+128*U+U*(N:ℝ)^(j+1))
        (by omega) (fun t ht => ih t (by rw [Nat.add_mul,one_mul]; omega))
      push_cast at hp hg
      rw [pow_succ (N:ℝ) j,← mul_assoc U] at hg
      rw [B.gross_cons,add_sub_cancel_left]
      exact short_rate hN' hn' hu (by positivity) (pair_rate hN' hn' hr he hp) hg
  have ha := all 0 (Nat.zero_le _) w (by simpa using hl)
  rw [pow_zero,mul_one] at ha
  linarith only [ha]

lemma estimate (I : Initial A c W (N^62) v)
    (hN : 2^60 ≤ N) (hn : Fintype.card Q ≤ N^32)
    (hH : 30*Fintype.card Q ≤ H) (hw : 241*H ≤ W) (hw' : W ≤ 2^31*N^57)
    (hL : L ≤ (N:ℝ)^180)
    (w : List α) (hl : w.length ≤ H) :
    B.gross A w ≤ 2*(N:ℝ)^30+1 := by
  have h₀ : 0 < N := by omega
  have hn' : (Fintype.card Q:ℝ) ≤ (N:ℝ)^32 := by exact_mod_cast hn
  have hN' : (2:ℝ)^60 ≤ N := by exact_mod_cast hN
  have h₁ : 1 ≤ (N:ℝ) := by linarith
  have hw'' : (W:ℝ) ≤ 2^31*(N:ℝ)^57 := by exact_mod_cast hw'
  have all (j : ℕ) (hj : j ≤ 240) :
      ∀ w : List α, w.length ≤ (j+1)*H →
        B.gross A w ≤ 2*(N:ℝ)^30+(N:ℝ)^j := by
    induction hj using Nat.decreasingInduction with
    | self =>
      apply sum_steps _ (B.gross_nil A) (a := 2^31*(N:ℝ)^57) (by positivity) (by positivity)
        ((Nat.cast_le.mpr hw).trans hw'')
      intro r _ a
      have hc : (6:ℝ)*2^31 ≤ (N:ℝ)^3 :=
        (show (6:ℝ)*2^31 ≤ (N:ℝ)^1 by rw [pow_one]; linarith).trans
          (pow_le_pow_right₀ h₁ (by decide))
      have h := (B.crude A a r).trans (mul_le_mul_of_nonneg_left hL (by norm_num))
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2^31*(N:ℝ)^57 by positivity),
        mul_le_mul_of_nonneg_right hc (show 0 ≤ (N:ℝ)^237 by positivity),
        show 0 ≤ (N:ℝ)^30 by positivity]
    | of_succ j hj ih =>
      let R := 2*(N:ℝ)^30+(N:ℝ)^(j+1)
      let U := (1+R)/(N:ℝ)^29
      have hR : 0 ≤ R := by unfold R; positivity
      have hU : 0 ≤ U := by unfold U; positivity
      have he : U*(N:ℝ)^29 = 1+R := div_mul_cancel₀ _ (by positivity)
      have hlen : (j+1+1)*H ≤ W :=
        (Nat.mul_le_mul_right _ (show j+1+1 ≤ 241 by omega)).trans hw
      have hs := short C B hN hn hH (by omega) hR hU he
        (fun r hr => ih r (hr.trans (Nat.mul_le_mul_right _ (by omega))))
      apply sum_steps _ (B.gross_nil A) (a := 2^31*(N:ℝ)^57) (by positivity) (by positivity)
        ((Nat.cast_le.mpr ((Nat.mul_le_mul_right _ (by omega : j+1 ≤ j+1+1)).trans hlen)).trans hw'')
      intro r hr a
      rw [Nat.add_mul,one_mul] at hlen
      have hp := C.pair_step B a (w := r) (M := R) (by omega)
        (fun t ht => ih t (by rw [Nat.add_mul,one_mul]; omega))
      have hg := C.initial_step B I a (w := r) (by omega) (by omega) hs
      push_cast at hp hg
      rw [B.gross_cons,add_sub_cancel_left]
      refine (long_rate hN' hn' hU (pair_rate hN' hn' hR he hp) hg).trans ?_
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr h₀ : (0:ℝ) < N)
      unfold R at he
      rw [pow_succ (N:ℝ) j] at he
      have hh : 3*(N:ℝ)^30 ≤ 2*(N:ℝ)^31 := by
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_left (show 3 ≤ 2*(N:ℝ) by linarith)
          (show 0 ≤ (N:ℝ)^30 by positivity)]
      linarith only [hh,one_le_pow₀ (n := 30) h₁,he,
        show 0 ≤ (N:ℝ)^j*N by positivity]
  simpa using all 0 (Nat.zero_le _) w (by simpa using hl)

end TwoHorizons
end TruthMines.Results.FourRendezvous.Cover
