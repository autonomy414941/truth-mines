module

public import TruthMines.MahlerPeriods.LinearComplexity
import Mathlib.Data.Nat.Log

/-!
# Automatic digit sequences

Use the finite-kernel definition. For an aligned block of length
q^k it suffices to know one evaluation of every element of the
kernel. Every length-n factor lies in two adjacent aligned blocks
of the next larger length.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Set

variable {b q n k : ℕ} {x : ℝ} {d : ℕ → ℤ}

/-- The q-kernel of a sequence, including the sequence itself. -/
def kernel (q : ℕ) (d : ℕ → ℤ) : Set (ℕ → ℤ) :=
  {f | ∃ k r : ℕ, r < q ^ k ∧ ∀ i, f i = d (q ^ k * i + r)}

def IsAutomatic (q : ℕ) (d : ℕ → ℤ) : Prop := (kernel q d).Finite

theorem IsAutomatic.finite_range (h : IsAutomatic q d) (hq : 1 < q) :
    (range d).Finite := by
  apply (h.image (fun f => f 0)).subset
  rintro _ ⟨i,rfl⟩
  let k := Nat.log q i + 1
  exact ⟨fun a => d (q^k * a + i), ⟨k,i,Nat.lt_pow_succ_log_self hq i,fun _ => rfl⟩,
    by simp⟩

private def record (q : ℕ) (d : ℕ → ℤ) (i : ℕ) (f : kernel q d) : range d :=
  ⟨f.val i, by
    obtain ⟨k, r, -, he⟩ := f.property
    exact ⟨_, (he i).symm⟩⟩

private theorem read_record {i j r : ℕ}
    (h : record q d i = record q d j) (hr : r < q ^ k) :
    d (q ^ k * i + r) = d (q ^ k * j + r) := by
  let f : kernel q d := ⟨fun a => d (q ^ k * a + r), k, r, hr, fun _ => rfl⟩
  exact congrArg Subtype.val (congrFun h f)

private theorem aligned {i j : ℕ} (hn : n ≤ q ^ k)
    (hr : i % q ^ k = j % q ^ k) (h₀ : record q d (i / q ^ k) = record q d (j / q ^ k))
    (h₁ : record q d (i / q ^ k + 1) = record q d (j / q ^ k + 1)) :
    block d n i = block d n j := by
  funext r
  let t := q ^ k
  have ht : 0 < t := r.val.zero_le.trans_lt (r.isLt.trans_le hn)
  have im := Nat.mod_lt i ht
  have idiv := Nat.div_add_mod i t
  have jdiv := Nat.div_add_mod j t
  change i % t = j % t at hr
  change n ≤ t at hn
  by_cases hs : i % t + r.val < t
  · have he := read_record (k := k) h₀ hs
    change d (t * (i / t) + _) = d (t * (j / t) + _) at he
    unfold block
    convert he using 2 <;> omega
  · have he := read_record (k := k) h₁ (show i % t + r.val - t < t by omega)
    rw [Nat.mul_succ, Nat.mul_succ] at he
    change d (t * (i / t) + t + _) = d (t * (j / t) + t + _) at he
    unfold block
    convert he using 2 <;> omega

private theorem aligned_count (hq : 1 < q) (h : IsAutomatic q d)
    (hn : n ≤ q ^ k) (ht : 0 < q ^ k) :
    words d n ≤ q ^ k * ((range d).ncard ^ (kernel q d).ncard) ^ 2 := by
  let E := kernel q d
  have : Finite E := h.to_subtype
  have : Finite (range d) := (h.finite_range hq).to_subtype
  let key (i : ℕ) : Fin (q ^ k) × (E → range d) × (E → range d) :=
    (⟨_, Nat.mod_lt i ht⟩, record q d (i / q ^ k), record q d (i / q ^ k + 1))
  have hf : (block d n).FactorsThrough key := by
    intro i j hij
    exact aligned hn (congrArg (fun a => a.1.val) hij)
      (congrArg (fun a => a.2.1) hij) (congrArg (fun a => a.2.2) hij)
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).mp hf
  unfold words
  rw [hg, range_comp]
  apply le_trans Set.ncard_image_le
  apply (Set.ncard_le_card _).trans
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fun, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, sq]

theorem IsAutomatic.words_le (h : IsAutomatic q d) (hq : 1 < q) (n : ℕ) (hn : 0 < n) :
    words d n ≤ q * ((range d).ncard ^ (kernel q d).ncard) ^ 2 * n := by
  have hl := Nat.lt_pow_succ_log_self hq n
  apply (aligned_count hq h hl.le (hn.trans hl)).trans
  rw [pow_succ', mul_right_comm q _ n]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne'))

/-- An explicit bound depending only on the two bases and the size
of the kernel. The input base q can differ from the digit base b. -/
theorem IsAutomatic.linearBound (h : IsAutomatic q (digit b x)) (hq : 1 < q) (hb : 1 < b) :
    LinearBound b x (q * (b ^ (kernel q (digit b x)).ncard) ^ 2) := by
  have hm : (range (digit b x)).ncard ≤ b := by
    let f (z : range (digit b x)) := digitFin hb x z.property.choose
    have he (z : range (digit b x)) : ((f z).val : ℤ) = z.val :=
      (digitFin_eq hb x _).trans z.property.choose_spec
    have hi : Function.Injective f := by
      intro i j hij
      exact Subtype.ext (by rw [← he i, ← he j, hij])
    simpa [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hi
  intro n hn
  apply (h.words_le hq n hn).trans
  gcongr

end TruthMines.MahlerPeriods.Digits
