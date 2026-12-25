module

public import TruthMines.Results.ProgressionColors.Phase
public import TruthMines.Results.ProgressionColors.HashCover

/-! # Packing sparse records and separating close words -/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [Nonempty ι] {k n M : ℕ}

omit [Fintype ι] in
theorem list_of_bound (S : Finset ι) (h : S.card ≤ k) :
    ∃ f : Fin k → ι, ∀ i ∈ S, ∃ l, f l = i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin k) (by simpa using h)
  let f (l : Fin k) := if hl : ∃ j, e j = l then (Classical.choose hl).val else Classical.arbitrary ι
  refine ⟨f, fun i hi => ⟨e ⟨i,hi⟩,?_⟩⟩
  have hex : ∃ j, e j = e ⟨i,hi⟩ := ⟨_,rfl⟩
  rw [show f (e ⟨i,hi⟩) = _ from dite_eq_left hex,e.injective (Classical.choose_spec hex)]

lemma ball_count (x : ι → Fin M) (k : ℕ) :
    #{y : ι → Fin M | #{i | x i ≠ y i} ≤ k} ≤ (Fintype.card ι * M)^k := by
  let ball : Finset (ι → Fin M) := {y : ι → Fin M | #{i | x i ≠ y i} ≤ k}
  have he (y : ↥ball) : ∃ f : Fin k → ι, ∀ i, x i ≠ y.val i → ∃ l, f l = i := by
    obtain ⟨f,h⟩ := list_of_bound _ (mem_filter.mp y.property).2
    exact ⟨f, fun i hi => h i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
  choose f hf using he
  let code (y : ↥ball) (l : Fin k) := (f y l, y.val (f y l))
  have hi : Function.Injective code := by
    intro y z h
    have hh (l) : f y l = f z l := congrArg Prod.fst (congrFun h l)
    have hv (l) : y.val (f y l) = z.val (f z l) := congrArg Prod.snd (congrFun h l)
    ext i : 2
    by_cases h₁ : x i = y.val i
    · by_cases h₂ : x i = z.val i
      · exact h₁.symm.trans h₂
      obtain ⟨l,hl⟩ := hf z i h₂
      simpa only [hh l,hl] using hv l
    obtain ⟨l,hl⟩ := hf y i h₁
    simpa only [← hh l,hl] using hv l
  have := Fintype.card_le_of_injective code hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at this
  exact this

abbrev Packed (n M k : ℕ) := Fin (M*n+1) × Fin (2*((n*M)^k))

theorem close_code (k : ℕ) (hM : 0 < M) :
    ∃ pack : (ι → Fin M) → Packed (Fintype.card ι) M k, ∀ x y, pack x = pack y →
      #{i | x i ≠ y i} ≤ k → x = y := by
  let near (x : ι → Fin M) : Finset (ι → Fin M) := {y | #{i | x i ≠ y i} ≤ k}
  have hn := Fintype.card_pos (α:=ι)
  have hs : (univ : Finset (ι → Fin M)).card < 2^(M * Fintype.card ι + 1) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,pow_succ,pow_mul]
    have := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=M)).le (Fintype.card ι)
    have hp : 0 < (2^M)^Fintype.card ι := by positivity
    omega
  obtain ⟨f,hf⟩ := exists_hashes univ near id ((Fintype.card ι*M)^k) _ (by positivity)
    (fun z _ => ball_count z k) hs
  choose key hk using fun x => hf x (mem_univ _)
  refine ⟨fun x => (key x,f (key x) x),fun x y h he => Eq.symm (hk x y
    (mem_filter.mpr ⟨mem_univ _,he⟩) ?_)⟩
  have hh : key x = key y := congrArg Prod.fst h
  have e : f (key x) x = f (key y) y := congrArg Prod.snd h
  rw [← hh] at e
  exact e.symm

def wrap (M : ℕ) (hM : 0 < M) (v : ℝ) : Fin M :=
  ⟨(⌊v⌋ % M).toNat,(Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr
    (Int.emod_lt_of_pos _ (by omega))⟩

theorem wrap_eq {x y : ℝ} (hM : 0 < M) (h : wrap M hM x = wrap M hM y)
    (hv : |x-y|+1 ≤ M) : ⌊x⌋ = ⌊y⌋ := by
  have he : ⌊x⌋ % (M:ℤ) = ⌊y⌋ % M := by
    have hh := congrArg (fun z : Fin M => (z.val:ℤ)) h
    simp only [wrap, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (M:ℤ) ≠ 0))] at hh
    exact hh
  have hd : (M:ℤ) ∣ ⌊y⌋-⌊x⌋ := Int.ModEq.dvd he
  have hu : (⌊y⌋:ℝ) - ⌊x⌋ < M := by
    linarith [neg_le_abs (x-y), Int.floor_le y,Int.lt_floor_add_one x]
  have hl : (⌊x⌋:ℝ) - ⌊y⌋ < M := by
    linarith [le_abs_self (x-y),Int.floor_le x,Int.lt_floor_add_one y]
  have ha : ⌊y⌋-⌊x⌋ < (M:ℤ) := by exact_mod_cast hu
  have hb : ⌊x⌋-⌊y⌋ < (M:ℤ) := by exact_mod_cast hl
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem floor_close {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x-y| ≤ 1 := by
  have hy := Int.floor_le x
  have hx := Int.lt_floor_add_one x
  rw [h] at hy hx
  exact abs_le.mpr (by constructor <;> linarith [Int.floor_le y,Int.lt_floor_add_one y])

end TruthMines.Results.ProgressionColors
