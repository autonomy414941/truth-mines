module

public import TruthMines.Results.BlackwellSharp.Condition

/-!
# Balancing the unforced right bits

A bin of probability z forces a one. On its complement the right uses
a private coin with probability (1/2−z)/(1−z). All the rational biases
are realized with one common finite alphabet.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {R I D : Type} [Fintype R]

def prob (f : R → Bool) := portion (fun w ↦ f w = true)

theorem prob_false (f : R → Bool) [Nonempty R] :
    portion (fun w ↦ f w = false) = 1 - prob f := by
  have hh := portion_sum f
  rw [Fintype.sum_bool] at hh
  unfold prob
  linarith

theorem portion_compl (E : R → Prop) [Nonempty R] :
    portion (fun r ↦ ¬ E r) = 1 - portion E := by
  have hh (r : R) : ind (¬ E r) = 1 - ind (E r) := by
    by_cases h : E r <;> simp [h]
  unfold portion
  simp_rw [hh]
  rw [avg_sub (fun _ ↦ 1) (fun r ↦ ind (E r)),avg_const]

theorem prob_count (f : R → Bool) [Nonempty R] :
    prob f = count f true / mass R := portion_count _ _

theorem coin_count {n k : ℕ} (h : k ≤ n) :
    count (fun i : Fin n ↦ decide (i.val < k)) true = k := by
  let e : Fin k ≃ {i : Fin n // i.val < k} :=
    ⟨fun i ↦ ⟨i.castLE h,i.isLt⟩,fun i ↦ ⟨i.val,i.property⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  have hh := Fintype.card_congr e
  simpa [Fintype.card_subtype,count] using hh.symm

def bias (z : ℝ) := (1/2-z)/(1-z)

theorem coins [Fintype I] [Nonempty R] (f : R → I)
    (h : ∀ i, portion (fun r ↦ f r = i) < 1/2) :
    ∃ (n : ℕ) (c : I → Fin n → Bool), 0 < n ∧
      ∀ i, prob (c i) = bias (portion (fun r ↦ f r = i)) := by
  let w (i : I) := count f i
  let L := Fintype.card R
  let d (i : I) := 2 * (L - w i)
  let a (i : I) := L - 2 * w i
  have hp := mass_pos R
  have hw (i : I) : 2*w i < L := by
    have hh := h i
    rw [portion_count,div_lt_iff₀ hp] at hh
    exact_mod_cast (show 2 * (w i:ℝ) < mass R by unfold w; linarith)
  have he (i : I) : 0 < d i := by unfold d; have := hw i; omega
  have ha (i : I) : a i ≤ d i := by unfold a d; have := hw i; omega
  let n := ∏ i, d i
  have hn : 0 < n := prod_pos fun i _ ↦ he i
  have hi (i : I) : ∃ q, n = d i * q := dvd_prod_of_mem d (mem_univ i)
  choose q hq using hi
  refine ⟨n, fun i u ↦ decide (u.val < a i * q i), hn, ?_⟩
  intro i
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hle : a i * q i ≤ n := (Nat.mul_le_mul_right _ (ha i)).trans_eq (hq i).symm
  rw [prob_count,coin_count hle,portion_count,bias,show mass (Fin n) = n by simp [mass],
    Nat.cast_mul]
  have hw' : 2*w i ≤ L := (hw i).le
  have hw'' : w i ≤ L := by omega
  have hd : (0:ℝ) < d i := by exact_mod_cast he i
  have hqi : (0:ℝ) < q i := by
    exact_mod_cast Nat.pos_of_mul_pos_left (show 0 < d i * q i by rwa [← hq])
  have hs : (w i:ℝ) < L := by exact_mod_cast (show w i < L by have := hw i; omega)
  rw [show (n:ℝ) = d i * (q i:ℝ) by exact_mod_cast hq i,
    mul_div_mul_right _ _ hqi.ne']
  change (a i:ℝ)/d i = (1/2-(w i:ℝ)/L)/(1-(w i:ℝ)/L)
  have hl : (0:ℝ) < L := hp
  have hd' : 0 < (L:ℝ) - w i := sub_pos.mpr hs
  have hc : 0 < 1 - (w i:ℝ)/L := sub_pos.mpr ((div_lt_one hl).mpr hs)
  unfold a d
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hw'',Nat.cast_sub hw',Nat.cast_mul,Nat.cast_ofNat]
  field_simp

variable [Fintype D] [Nonempty R] [Nonempty D]

def flipOn (E : R → Prop) (c : D → Bool) (w : R × D) : Bool := if E w.1 then true else c w.2

theorem fair (E : R → Prop) (c : D → Bool) (hz : portion E < 1/2)
    (hc : prob c = bias (portion E)) : prob (flipOn E c) = 1/2 := by
  have hh (r : R) (d : D) : ind (flipOn E c (r,d) = true) =
      ind (E r) + ind (¬ E r) * ind (c d = true) := by
    by_cases h : E r <;> simp [flipOn,h]
  unfold prob portion
  rw [avg_prod]
  simp_rw [hh,avg_add (fun _ ↦ ind _) (fun d ↦ _ * ind (c d = true)),avg_const,avg_const_mul]
  rw [avg_add]
  change portion E + avg (fun r ↦ ind (¬E r)*prob c) = _
  rw [show avg (fun r ↦ ind (¬E r)*prob c) = prob c * portion (fun r ↦ ¬E r) by
    simp only [portion,mul_comm _ (prob c),avg_const_mul]]
  rw [portion_compl,hc,bias,div_mul_cancel₀ _ (by linarith)]
  ring

end TruthMines.BMC.Corner.Sharp
