module

public import TruthMines.Results.PairedPartitions.Obstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.PairedPartitions

open Finset
open scoped BigOperators Classical

variable {K : Type} [Field K] [Algebra P K] [Fintype K]

def flag {V : Type} (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

lemma flag_sum {V : Type} [Fintype V] (S : Finset V) : ∑ v, flag S v = (#S : ℝ) := by
  simp [flag]

lemma flag_ip {V : Type} [Fintype V] {S T : Finset V} (h : S ⊆ T) :
    ip (flag S) (flag T) = (#S : ℝ) := by
  rw [← flag_sum]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ S
  · simp [flag, hv, h hv]
  · simp [flag, hv]

def pull (l : K) (g : Triple K → ℝ) (s : Slot K) : ℝ := g (block l s)

def push (l : K) (f : Slot K → ℝ) (v : Triple K) : ℝ := ∑ s ∈ fibre l univ v, f s

lemma push_sum (l : K) (f : Slot K → ℝ) : ∑ v, push l f v = ∑ s, f s :=
  sum_fiberwise_of_maps_to (g := block l) (fun _ _ => mem_univ _) f

lemma push_pull_ip (l : K) (f : Slot K → ℝ) (g : Triple K → ℝ) :
    ip (push l f) g = ip f (pull l g) := by
  rw [ip, ip, ← push_sum l (fun s => f s * pull l g s)]
  apply sum_congr rfl
  intro v _
  rw [push, sum_mul]
  apply sum_congr rfl
  intro s hs
  change f s * g v = f s * g (block l s)
  rw [(mem_filter.mp hs).2]

lemma push_flag (l : K) (S : Finset (Slot K)) (v : Triple K) :
    push l (flag S) v = (#(fibre l S v) : ℝ) := by
  simp [push, fibre, flag]
  apply congrArg Finset.card
  ext s
  simp [and_comm]

lemma fibre_size (l : K) (v : Triple K) : #(fibre l univ v) = 15 := by
  have hc (i : Fin 3) (c : P) :
      (∑ w, if label l i c w = v then (1:ℕ) else 0) = 1 := by
    calc
      _ = ∑ z : Triple K, if z = v then (1:ℕ) else 0 :=
        Fintype.sum_equiv ((dir l i).perm c) _ _ (fun _ => rfl)
      _ = 1 := by simp
  calc
    _ = ∑ s, if block l s = v then (1:ℕ) else 0 := by simp [fibre]
    _ = ∑ i, ∑ c, ∑ w, if label l i c w = v then (1:ℕ) else 0 := by
      simp only [Fintype.sum_prod_type, block]
      rfl
    _ = 15 := by simp [hc, P, ZMod.card]

omit [Fintype K] in
lemma block_zero (l : K) (s : Slot K) : block l s = 0 ↔ s.2.2 = 0 := label_zero_iff _ _ _ _

lemma fibre_slots (l : K) {v : Triple K} (hv : v ≠ 0) :
    #(fibre l (slots K) v) = 15 := by
  have he : fibre l (slots K) v = fibre l univ v := by
    ext s
    simp only [fibre, mem_filter, slots, mem_univ, true_and]
    exact and_iff_right_of_imp fun h z => hv (h.symm.trans ((block_zero l s).mpr z))
  rw [he, fibre_size]

lemma push_pull (l : K) (g : Triple K → ℝ) : push l (pull l g) = (15:ℝ) • g := by
  funext v
  calc
    _ = ∑ _s ∈ fibre l univ v, g v := by
      apply sum_congr rfl
      intro s hs
      rw [pull, (mem_filter.mp hs).2]
    _ = _ := by simp [fibre_size]

lemma pull_norm (l : K) (g : Triple K → ℝ) : ip (pull l g) (pull l g) = 15 * ip g g := by
  rw [← push_pull_ip, push_pull, ip_smulL]

lemma angle {l r : K} (h : gap l r) {f g : Triple K → ℝ}
    (hf : centered f) (hg : centered g) :
    4 * |ip (pull l f) (pull r g)| ≤ 29 * (ip f f + ip g g) := by
  simpa only [ip, pull, block, Fintype.sum_prod_type, sq] using h f g hf hg


lemma angular_bound {l r : K} (h : gap l r) (f : Slot K → ℝ)
    (hl : centered (push l f)) (hr : centered (push r f)) :
    ip (push l f) (push l f) + ip (push r f) (push r f) ≤ 59/2 * ip f f := by
  have ha := (le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 4))
    (angle h hl hr))
  have hi := ip_square (pull l (push l f) + pull r (push r f)) f (59/2)
  rw [ip_addL, ip_addR, ip_addR, pull_norm, pull_norm, ip_comm (pull r _) (pull l _),
    ip_comm (_ + _) f, ip_addR, ← push_pull_ip l f, ← push_pull_ip r f] at hi
  linarith only [hi, ha]

lemma norm_flag (l : K) (U : Finset (Slot K)) :
    15 * ip (flag U) (flag U) - ip (push l (flag U)) (push l (flag U)) = (cut l U : ℝ) := by
  rw [flag_ip (Subset.refl _), ← flag_sum, ← push_sum l, mul_sum, ip, ← sum_sub_distrib, cut,
    Nat.cast_sum]
  apply sum_congr rfl
  intro v _
  have hsub : fibre l U v ⊆ fibre l univ v :=
    filter_subset_filter _ (subset_univ _)
  have hc := card_le_card hsub
  rw [fibre_size] at hc
  rw [push_flag, Nat.cast_mul, Nat.cast_sub hc, Nat.cast_ofNat]
  ring

/-- The fibre energy does not change when we subtract a function constant
on each fibre. -/
lemma shift_energy (l : K) (f : Slot K → ℝ) (g : Triple K → ℝ) :
    15 * ip (f - pull l g) (f - pull l g)
      - ip (push l (f - pull l g)) (push l (f - pull l g)) =
    15 * ip f f - ip (push l f) (push l f) := by
  have hs : push l (f - pull l g) = push l f - (15:ℝ) • g := by
    rw [← push_pull l g]
    funext v
    simp [push, sum_sub_distrib]
  rw [hs]
  simp only [ip_subL, ip_subR, ip_smulL, ip_smulR, pull_norm,
    ip_comm (pull l g) f, ip_comm g (push l f), push_pull_ip]
  ring

end TruthMines.Results.PairedPartitions
