module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Results.AvoidingThreshold.Images
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An upper bound of 2(1 − log 2)n² + O(n) on the avoiding threshold

Let `m` be the minimum live rank up to time `L+n`. At each time `t<L`
compare the current image with one obtained by prepending a word of
length at most `2(L+n)-t`. Starting at rank `m`, the auxiliary word
can afford at least `(L-t)/n` more rank drops.

For each unit of rank decrease, the quantity
`H = n² + n(n-k+m) - L + t` grows by a factor at most `1+1/n` if
we account for just one unit at a time. This gives a discrete
logarithmic bound with no limiting or rounding assumptions.
-/

open Finset TruthMines.Core.Automata Real

@[expose] public section

namespace TruthMines.Results.AvoidingThreshold

private lemma log_estimate {a b d c : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (h : d*(b-a) ≤ c*a) : d*(log b - log a) ≤ c := by
  rw [← log_div hb.ne' ha.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) hd).trans ?_
  rw [div_sub_one ha.ne', ← mul_div_assoc]
  exact (div_le_iff₀ ha).mpr h

private noncomputable def scale (n m L k t : ℕ) : ℝ :=
  (n:ℝ)^2 + n*((n:ℝ)-k+m) - L + t

private lemma terminal {n m L k t : ℕ} (hn : 0 < n) (hk : k ≤ n) (hm : m ≤ k)
    (ht : L ≤ t) :
    (n:ℝ)*(log (2*(n:ℝ)^2) - log (scale n m L k t)) ≤ (k:ℝ)-m := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hm' : (m:ℝ) ≤ k := by exact_mod_cast hm
  have ht' : (L:ℝ) ≤ t := by exact_mod_cast ht
  have hs : (n:ℝ)^2 ≤ scale n m L k t := by
    unfold scale
    linarith only [ht',mul_nonneg hn'.le (by linarith : 0 ≤ (n:ℝ)-k+m)]
  refine log_estimate (lt_of_lt_of_le (by positivity) hs) (by positivity) hn'.le ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hm'))
  unfold scale
  linarith only [mul_le_mul_of_nonneg_left ht' hn'.le]

private lemma advance {n m L k k' t s : ℕ} (hn : 0 < n) (hk : k' < k)
    (hs : n*s + L + n*k ≤ n*(n+m) + t) :
    0 < scale n m L k t ∧
    (n:ℝ)*(log (scale n m L k' (t+s)) - log (scale n m L k t)) ≤ (k:ℝ)-k' := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs' : (n:ℝ)*s + L + n*k ≤ (n:ℝ)*(n+m) + t := by exact_mod_cast hs
  have hb : (n:ℝ)^2 + n*s ≤ scale n m L k t := by unfold scale; linarith only [hs']
  have hp : 0 < scale n m L k t := lt_of_lt_of_le (by positivity) hb
  have hk' : (k':ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hd : 1 ≤ (k:ℝ)-k' := by linarith only [hk']
  have he : scale n m L k' (t+s) = scale n m L k t + n*((k:ℝ)-k') + s := by
    unfold scale
    rw [Nat.cast_add]
    ring
  rw [he]
  have hnn : 0 ≤ (k:ℝ)-k' := by linarith only [hd]
  refine ⟨hp,log_estimate hp (by positivity) hn'.le ?_⟩
  have hns : 0 ≤ (n:ℝ)*s := by positivity
  linarith only [mul_le_mul_of_nonneg_left hb hnn,mul_le_mul_of_nonneg_right hd hns]

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {q : Q}

private lemma auxiliary {B : ℕ} (h : ∀ w : List α, w.length ≤ 2*B + Fintype.card Q →
    q ∈ A.image univ w) (ha : ∃ w, q ∉ A.image univ w)
    (v : List α) (hv : v.length ≤ B) (j : ℕ) (hj : Fintype.card Q*j ≤ B) :
    ∃ z : List α, z.length ≤ B + Fintype.card Q*j ∧ #(live A q z) + j ≤ #(live A q v) := by
  induction j with
  | zero => exact ⟨v,by simpa,by simp⟩
  | succ j ih =>
    rw [Nat.mul_succ] at hj ⊢
    obtain ⟨z,hz,hcard⟩ := ih (by omega)
    obtain ⟨u,hu,hu'⟩ := drop h ha z (by omega)
    exact ⟨z ++ u,by rw [List.length_append]; omega,by omega⟩

private lemma step {L m : ℕ}
    (h : ∀ w : List α, w.length ≤ 2*(L+Fintype.card Q) + Fintype.card Q →
      q ∈ A.image univ w) (ha : ∃ w, q ∉ A.image univ w)
    (v : List α) (hv : v.length ≤ L+Fintype.card Q) (hm : #(live A q v) = m)
    (w : List α) (hw : w.length < L) (hk : m ≤ #(live A q w)) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧
      #(live A q (w ++ u)) < #(live A q w) ∧
      Fintype.card Q*u.length + L + Fintype.card Q*#(live A q w) ≤
        Fintype.card Q*(Fintype.card Q + m) + w.length := by
  let n := Fintype.card Q
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨q⟩
  let j := (L+n-w.length)/n
  have hj : n*j ≤ L+n-w.length := Nat.mul_div_le _ _
  have hj' : L-w.length ≤ n*j := by
    have := Nat.lt_mul_div_succ (L+n-w.length) hn
    rw [Nat.mul_succ] at this
    unfold j
    omega
  obtain ⟨z,hz,hc⟩ := auxiliary h ha v hv j (by change n*j ≤ L+n; omega)
  change z.length ≤ L+n+n*j at hz
  have hlt : #(live A q z) < #(live A q w) := by
    have : 0 < j := Nat.pos_of_mul_pos_left (by omega : 0 < n*j)
    omega
  obtain ⟨u,hu,hdrop⟩ := compare_images h z w (by change z.length+w.length+n ≤ 2*(L+n)+n; omega) hlt
  refine ⟨u,by omega,hdrop,?_⟩
  change u.length + _ ≤ n + _ at hu
  have htotal : u.length + #(live A q w) + j ≤ n+m := by omega
  have hmul := Nat.mul_le_mul_left n htotal
  rw [mul_add,mul_add] at hmul
  change n * _ + L + n * _ ≤ n * (n + m) + _
  omega

private lemma growth {L m : ℕ}
    (h : ∀ w : List α, w.length ≤ 2*(L+Fintype.card Q) + Fintype.card Q →
      q ∈ A.image univ w) (ha : ∃ w, q ∉ A.image univ w)
    (v : List α) (hv : v.length ≤ L+Fintype.card Q) (hm : #(live A q v) = m)
    (hmin : ∀ z : List α, z.length ≤ L+Fintype.card Q → m ≤ #(live A q z))
    (w : List α) (hw : w.length ≤ L+Fintype.card Q) :
    0 < scale (Fintype.card Q) m L #(live A q w) w.length ∧
    (Fintype.card Q:ℝ)*(log (2*(Fintype.card Q:ℝ)^2) -
      log (scale (Fintype.card Q) m L #(live A q w) w.length)) ≤ (#(live A q w):ℝ)-m := by
  have hn : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
  have hk := card_le_univ (live A q w)
  rcases le_or_gt L w.length with ht | ht
  · refine ⟨?_,terminal hn hk (hmin w hw) ht⟩
    have hh : (L:ℝ) ≤ w.length := by exact_mod_cast ht
    have hkn : (#(live A q w):ℝ) ≤ Fintype.card Q := by exact_mod_cast hk
    have hpos : 0 < (Fintype.card Q:ℝ) := by exact_mod_cast hn
    have := sub_nonneg.mpr hkn
    unfold scale
    linarith only [hh,show 0 < (Fintype.card Q:ℝ)^2 + (Fintype.card Q:ℝ)*
      ((Fintype.card Q:ℝ)-#(live A q w)+m) by positivity]
  obtain ⟨u,hu,hd,hs⟩ := step h ha v hv hm w ht (hmin w hw)
  obtain ⟨hp,hlog⟩ := advance hn hd hs
  obtain ⟨_,hg⟩ := growth h ha v hv hm hmin (w ++ u) (by rw [List.length_append]; omega)
  rw [List.length_append] at hg
  exact ⟨hp,by linarith only [hg,hlog]⟩
termination_by #(live A q w)

private lemma half_bound {L : ℕ}
    (h : ∀ w : List α, w.length ≤ 2*(L+Fintype.card Q) + Fintype.card Q →
      q ∈ A.image univ w) (ha : ∃ w, q ∉ A.image univ w) :
    (L:ℝ) ≤ (1-log 2)*(Fintype.card Q:ℝ)^2 := by
  let n := Fintype.card Q
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨q⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let ranks : Set ℕ := {m | ∃ v : List α, v.length ≤ L+n ∧ #(live A q v) = m}
  have hr : ranks.Nonempty := ⟨_,[],by simp,rfl⟩
  obtain ⟨v,hv,hm⟩ := Nat.sInf_mem hr
  have hmin : ∀ z : List α, z.length ≤ L+n → sInf ranks ≤ #(live A q z) :=
    fun z hz => Nat.sInf_le ⟨z,hz,rfl⟩
  obtain ⟨hp,hg⟩ := growth h ha v hv hm hmin [] (by simp)
  let m := sInf ranks
  let k := #(live A q [])
  change 0 < scale n m L k 0 at hp
  change (n:ℝ)*(log (2*(n:ℝ)^2) - log (scale n m L k 0)) ≤ (k:ℝ)-m at hg
  have hl := log_estimate (show 0 < (n:ℝ)^2 by positivity) hp
    (sq_nonneg (n:ℝ)) (c := scale n m L k 0 - (n:ℝ)^2) (by rw [mul_comm])
  rw [log_mul (by norm_num) (by positivity)] at hg
  change (L:ℝ) ≤ (1-log 2)*(n:ℝ)^2
  have hscale : scale n m L k 0 = (n:ℝ)^2 + n*((n:ℝ)-k+m) - L := by simp [scale]
  linarith only [mul_le_mul_of_nonneg_left hg hn'.le,hl,hscale]

/-- Every avoidable state of a complete deterministic automaton on `n`
states can be avoided in at most `2(1-log 2)n² + 3n + 2` letters. -/
theorem avoiding_word_proof (A : Automaton Q α) (q : Q) (ha : ∃ w, q ∉ A.image univ w) :
    ∃ w : List α, q ∉ A.image univ w ∧
      (w.length : ℝ) ≤ 2*(1-log 2)*(Fintype.card Q:ℝ)^2 + 3*Fintype.card Q + 2 := by
  let n := Fintype.card Q
  let lengths : Set ℕ := {l | ∃ w : List α, w.length = l ∧ q ∉ A.image univ w}
  have he : lengths.Nonempty := by
    obtain ⟨w,hw⟩ := ha
    exact ⟨_,w,rfl,hw⟩
  obtain ⟨w,hw,hq⟩ := Nat.sInf_mem he
  refine ⟨w,hq,?_⟩
  have hnonneg : 0 ≤ (1-log 2)*(n:ℝ)^2 :=
    mul_nonneg (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) (sq_nonneg _)
  let L := (w.length - (3*n+1))/2
  have hL : (L:ℝ) ≤ (1-log 2)*(n:ℝ)^2 := by
    by_cases hshort : w.length ≤ 3*n
    · have hzero : L = 0 := by unfold L; omega
      simpa only [hzero,Nat.cast_zero] using hnonneg
    apply half_bound _ ha
    intro z hz
    by_contra hc
    have : sInf lengths ≤ z.length := Nat.sInf_le ⟨z,rfl,hc⟩
    change z.length ≤ 2*(L+n)+n at hz
    unfold L at hz
    omega
  have ht : (w.length:ℝ) ≤ 2*(L:ℝ)+3*n+2 := by
    exact_mod_cast (show w.length ≤ 2*L+3*n+2 by unfold L; omega)
  change (w.length:ℝ) ≤ 2*(1-log 2)*(n:ℝ)^2+3*n+2
  linarith only [ht,hL]

/-- In a strongly connected synchronizing automaton with at least two
states this bound holds for every target. -/
theorem avoiding_threshold_proof (A : Automaton Q α) (hsync : A.IsSynchronizing)
    (hsc : A.IsStronglyConnected) (hn : 2 ≤ Fintype.card Q) (q : Q) :
    ∃ w : List α, q ∉ A.image univ w ∧
      (w.length : ℝ) ≤ 2*(1-log 2)*(Fintype.card Q:ℝ)^2 + 3*Fintype.card Q + 2 := by
  apply avoiding_word_proof
  obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card hn q
  obtain ⟨w,x,hw⟩ := hsync
  obtain ⟨u,hu⟩ := hsc x y
  refine ⟨w ++ u,fun h => hy ?_⟩
  obtain ⟨z,_,hz⟩ := A.mem_image.mp h
  rwa [A.eval_append,hw,hu] at hz

end TruthMines.Results.AvoidingThreshold
