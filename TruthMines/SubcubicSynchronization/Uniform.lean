import TruthMines.SubcubicSynchronization.Kernel
import TruthMines.SubcubicSynchronization.Reduction

/-!
# Weighted tests including states outside short images

Use the slow set as an alternative starting row in the game. It gives
a lower bound on the value, hence a positive atom in the optimal row.
Steering that atom once bounds the deficit of coverage at every state.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization.Game

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {c : ℝ} {S : Finset Q} {k : ℕ}

private lemma competitor [Nonempty Q] (H : Slow A k S)
    (hc : c * (Fintype.card Q : ℝ)^2 = 90 * k) (w : List α) :
    81 * (#S : ℝ) ≤ score A c (fun x => if x ∈ S then 9 else 0) w := by
  let q (x : Q) : ℝ := if x ∈ S then 9 else 0
  have hq (x) : 0 ≤ q x := by unfold q; split <;> norm_num
  have he : total q = 9*(#S:ℝ) := by simp [total,q,sum_ite_mem,mul_comm]
  have hb : (9:ℝ)/10 * #(A.image S w) ≤ potential (push A q w) := by
    calc
      _ = ∑ _j ∈ A.image S w, utility 9 := by norm_num [utility,mul_comm]
      _ ≤ ∑ j ∈ A.image S w, utility (push A q w j) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨x,hx,rfl⟩ := A.mem_image.mp hj
        have h9 : (9:ℝ) ≤ push A q w (A.eval x w) := by
          simpa [show q x = 9 by simp [q,hx]] using le_push hq A w x
        simpa [add_sub_cancel] using utility_increase (by norm_num : (0:ℝ) ≤ 9)
          (sub_nonneg.mpr h9)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun j _ _ => utility_nonneg (push_nonneg hq A w j)
  have he' : (Fintype.card Q:ℝ)^2 * ↑(#S - #(A.image S w)) ≤ k * (w.length : ℝ) := by
    exact_mod_cast H w
  rw [Nat.cast_sub (A.card_image_le S w)] at he'
  have hn : (0:ℝ) < Fintype.card Q := by positivity
  have hl : 90*((#S:ℝ) - #(A.image S w)) ≤ c * w.length := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
    linarith only [he',congrArg (fun z : ℝ => z * w.length) hc]
  change _ ≤ score A c q w
  unfold score
  linarith only [he,hb,hl]

lemma value_le (D : Game A c) : D.expected D.mass ≤ 99 * total D.mass := by
  have he : potential D.mass ≤ total D.mass := sum_le_sum fun x _ =>
    div_le_self (D.nonneg x) (le_add_of_nonneg_right (D.nonneg x))
  have hm := D.minimum []
  simp only [score,push_nil,List.length_nil,Nat.cast_zero,mul_zero] at hm
  linarith only [hm,he]

lemma value_ge [Nonempty Q] (D : Game A c) (H : Slow A k S)
    (hc : c * (Fintype.card Q : ℝ)^2 = 90 * k) : 81 * (#S : ℝ) ≤ D.expected D.mass := by
  let q (x : Q) : ℝ := if x ∈ S then 9 else 0
  have hq (x) : 0 ≤ q x := by unfold q; split <;> norm_num
  have ht : total q ≤ 100 * Fintype.card Q + 1 := by
    simp only [total,q,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    have h : (#S : ℝ) ≤ Fintype.card Q := by exact_mod_cast card_le_univ S
    linarith only [h,Nat.cast_nonneg (α := ℝ) (#S)]
  calc
    _ = ∑ i, D.weight i * (81 * (#S:ℝ)) := by rw [← Finset.sum_mul,D.unit,one_mul]
    _ ≤ D.expected q := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (competitor H hc _) (D.positive i)
    _ ≤ _ := D.maximum _ hq ht

lemma heavy [Nonempty Q] (D : Game A c) (H : Slow A k S)
    (hc : c * (Fintype.card Q : ℝ)^2 = 90 * k)
    (hs : Fintype.card Q ≤ k * #S) : ∃ x, 1 ≤ 2 * k * D.mass x := by
  obtain ⟨x, _, hx⟩ := exists_max_image univ D.mass univ_nonempty
  have he : total D.mass ≤ Fintype.card Q * D.mass x := by
    simpa [total] using sum_le_sum hx
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hn : (0:ℝ) < Fintype.card Q := by positivity
  have hs' : (Fintype.card Q:ℝ) ≤ k * (#S:ℝ) := by exact_mod_cast hs
  refine ⟨x, ?_⟩
  apply le_of_mul_le_mul_left _ hn
  linarith only [hs',mul_le_mul_of_nonneg_left ((D.value_ge H hc).trans
    (D.value_le.trans (mul_le_mul_of_nonneg_left he (by norm_num)))) hk, hn]

theorem cover_deficit [Nonempty Q] (D : Game A c) (H : Slow A k S)
    (hc : c * (Fintype.card Q : ℝ)^2 = 90 * k)
    (hs : Fintype.card Q ≤ k * #S) (hsc : A.IsStronglyConnected) (x : Q) :
    Fintype.card Q * (1 - D.cover x) ≤ 180 * (k:ℝ)^2 := by
  obtain ⟨y,hy⟩ := D.heavy H hc hs
  obtain ⟨u,hu,hu'⟩ := A.exists_word_le_pred_card hsc y x
  have hn : (0:ℝ) < Fintype.card Q := by positivity
  have hl : (u.length:ℝ) ≤ Fintype.card Q := by exact_mod_cast hu.trans (Nat.pred_le _)
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hcp : 0 ≤ c := nonneg_of_mul_nonneg_left (hc.ge.trans' (by positivity)) (by positivity)
  have hb := D.uncovered_le u y
  rw [hu'] at hb
  have h := calc
    1 - D.cover x ≤ 2 * k * D.mass y * (1 - D.cover x) :=
      le_mul_of_one_le_left (sub_nonneg.mpr (D.cover_le x)) hy
    _ ≤ 2 * k * (c * Fintype.card Q) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hl hcp)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h hn.le,congrArg (fun z : ℝ => z*k) hc]


lemma shift_bound [Nonempty Q] (D : Game A c)
    (hc : c * (Fintype.card Q : ℝ)^2 = 90 * k) (u : List α)
    (hu : 90 * k * u.length ≤ Fintype.card Q ^ 2) (x : Q) :
    (Fintype.card Q:ℝ)^2 * (D.localLoad (push A D.mass u) x - D.localLoad D.mass x)^2 ≤
      1260 * k * u.length := by
  let y := D.localLoad (push A D.mass u) x
  let b := D.localLoad D.mass x
  have hn : (0:ℝ) < Fintype.card Q := by positivity
  have hl : 90 * (k:ℝ) * u.length ≤ (Fintype.card Q:ℝ)^2 := by exact_mod_cast hu
  have he : c * u.length ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
    linarith only [hl,congrArg (fun z : ℝ => z * u.length) hc]
  have hb : b ≤ 9 := D.localLoad_le x
  have hy : (y - b)^2 ≤ 1 + y :=
    le_trans (D.load_shift u x) ((mul_le_of_le_one_left
      (add_nonneg (D.cover_nonneg x) (D.localLoad_nonneg (push_nonneg D.nonneg _ _) x))
        he).trans (add_le_add_left (D.cover_le x) _))
  have hm : y ≤ 13 := by
    by_contra! h
    nlinarith only [hb,h,hy,sq_nonneg (y-b-4)]
  have hh : (y - b)^2 ≤ c * u.length * 14 := by
    have hcp : 0 ≤ c := nonneg_of_mul_nonneg_left (hc.ge.trans' (by positivity)) (by positivity)
    exact (D.load_shift u x).trans (mul_le_mul_of_nonneg_left
      (by change D.cover x + y ≤ _; linarith only [hm,D.cover_le x]) (by positivity))
  change _ * (y-b)^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (Fintype.card Q:ℝ)),
    congrArg (fun z : ℝ => z * u.length) hc]

lemma load_lower [Nonempty Q] (D : Game A c) (H : Slow A k S)
    (hc : c * (Fintype.card Q : ℝ)^2 = 90 * k) (hk : 0 < k)
    (hs : Fintype.card Q ≤ k * #S) (hsc : A.IsStronglyConnected)
    (hn : 100000 * k^3 ≤ Fintype.card Q) (x : Q) :
    1 ≤ 4 * (k:ℝ) * D.localLoad D.mass x := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : 100000 * (k:ℝ)^3 ≤ Fintype.card Q := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < Fintype.card Q := by positivity
  have he : (k:ℝ)^2 ≤ (k:ℝ)^3 := pow_le_pow_right₀ hk' (by norm_num)
  have he' : (k:ℝ) ≤ (k:ℝ)^2 := le_self_pow₀ hk' (by norm_num)
  have hcov : (3:ℝ)/4 ≤ D.cover x := by
    apply le_of_mul_le_mul_left _ hn₀
    linarith only [D.cover_deficit H hc hs hsc x, he, hn',sq_nonneg (k:ℝ)]
  obtain ⟨y,hy⟩ := D.heavy H hc hs
  obtain ⟨u,hu,hu'⟩ := A.exists_word_le_pred_card hsc y x
  have hul : u.length ≤ Fintype.card Q := hu.trans (Nat.pred_le _)
  have hu₁ : 90 * k * u.length ≤ Fintype.card Q ^ 2 := by
    rw [sq]
    refine Nat.mul_le_mul ?_ hul
    suffices (90:ℝ) * k ≤ Fintype.card Q by exact_mod_cast this
    linarith only [hk',he,he',hn']
  let a := D.localLoad (push A D.mass u) x
  let b := D.localLoad D.mass x
  have hq : D.mass y ≤ push A D.mass u x := by
    simpa [hu'] using le_push D.nonneg A u y
  have hka : 3 ≤ 8 * (k:ℝ) * a := by
    have ha : (3:ℝ)/4 * D.mass y ≤ a :=
      le_trans (mul_le_mul hcov hq (D.nonneg y) (D.cover_nonneg x))
        (D.atom_le_load (push_nonneg D.nonneg A u) x)
    linarith only [hy,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) k)]
  have hu' : (u.length:ℝ) ≤ Fintype.card Q := by exact_mod_cast hul
  have hvar : (Fintype.card Q:ℝ)^2 * (a-b)^2 ≤
      1260 * k * Fintype.card Q :=
    (D.shift_bound hc u hu₁ x).trans (mul_le_mul_of_nonneg_left hu' (by positivity))
  have hsquare : (8 * (k:ℝ) * (a-b))^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn₀)
    linarith only [mul_le_mul_of_nonneg_left hvar (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_right hn' hn₀.le, sq_nonneg (Fintype.card Q:ℝ)]
  have ht : 8 * (k:ℝ) * (a-b) ≤ 1 := by nlinarith only [hsquare]
  change 1 ≤ 4 * (k:ℝ) * b
  linarith only [ht,hka]

end TruthMines.SubcubicSynchronization.Game
