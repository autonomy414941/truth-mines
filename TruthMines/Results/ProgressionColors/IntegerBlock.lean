module

public import TruthMines.Results.ProgressionColors.TwoRecords
public import TruthMines.Results.ProgressionColors.Scale

/-! # Eliminating a step on a listed block -/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors
open Finset Real

variable {p t k a b d : ℕ}

def integral (v : Vec p t) (k : ℕ) : Prop :=
  ∀ i, (∃ z : ℤ, v i = z) ∧ |v i| ≤ (2:ℝ)^(4*k)

def header (k : ℕ) (v : Vec p t) (i : Fin p) : Fin (2^(9*k)+1) :=
  ⟨min (2^(9*k)) ⌊sq v i⌋₊, Nat.lt_succ_iff.mpr (min_le_left _ _)⟩

lemma header_spec {v : Vec p t} (hv : integral v k) (ht : t ≤ 2^k) (i : Fin p) :
    ((header k v i).val:ℝ) = sq v i := by
  choose z hz using fun j => (hv (i,j)).1
  let Z := ∑ j, (z j).natAbs ^ 2
  have he : sq v i = Z := by
    unfold sq Z; push_cast
    apply sum_congr rfl
    intro j _
    rw [hz, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hb : (Z:ℝ) ≤ 2^(9*k) := by
    rw [← he]
    calc
      _ ≤ ∑ _j : Fin t, ((2:ℝ)^(4*k))^2 := by
        apply sum_le_sum
        intro j _
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hv (i,j)).2 2
      _ = (t:ℝ)*((2:ℝ)^(4*k))^2 := by simp
      _ ≤ (2:ℝ)^k*((2:ℝ)^(4*k))^2 := by gcongr; exact_mod_cast ht
      _ = _ := by rw [←pow_mul,←pow_add]; congr 1; omega
  have hh : Z ≤ 2^(9*k) := by exact_mod_cast hb
  simp only [header, he,Nat.floor_natCast,min_eq_right hh]

lemma step_bounds (x y g : Vec p t) (hx : integral x k) (hy : integral y k)
    (h : ∀ i, y i = x i + g i) (hne : ∃ i, g i ≠ 0) :
    1 ≤ mass g ∧ mass g ≤ ((p:ℝ)*t)*(2*2^(4*k):ℝ)^2 := by
  constructor
  · obtain ⟨i,hi⟩ := hne
    obtain ⟨a,ha⟩ := (hx i).1
    obtain ⟨b,hb⟩ := (hy i).1
    have hg : g i = ((b-a : ℤ):ℝ) := by push_cast; linarith [h i]
    have hn : b-a ≠ 0 := by intro e; rw [e,Int.cast_zero] at hg; contradiction
    have h1 : (1:ℤ) ≤ |b-a| := by have := abs_pos.mpr hn; omega
    have h2 : (1:ℝ) ≤ |g i| := by rw [hg]; exact_mod_cast h1
    refine le_trans ?_ (single_le_sum (f:=fun i => g i^2) (fun _ _ => sq_nonneg _) (mem_univ i))
    simpa using one_le_pow₀ h2 (n:=2)
  · have hh (i) : g i^2 ≤ (2*2^(4*k):ℝ)^2 := by
      have ha := abs_le.mp (hx i).2
      have hb := abs_le.mp (hy i).2
      have hv : |g i| ≤ 2*2^(4*k) := abs_le.mpr (by constructor <;> linarith [h i])
      simpa using pow_le_pow_left₀ (abs_nonneg _) hv 2
    simpa [mass] using sum_le_sum (s:=univ) (fun i _ => hh i)

def rescale (v : Vec p t) (i : ℕ) : Vec p t :=
  fun l => v l * ((p:ℝ)*t) / 2^i

lemma active_scale (g : Vec p t) (hp : 0 < p) (ht : 0 < t)
    (hk : 1 ≤ k) (hn : p*t ≤ 2^k) (hlo : 1 ≤ mass g)
    (hhi : mass g ≤ ((p:ℝ)*t)*(2*2^(4*k):ℝ)^2) :
    ∃ i : Fin (6*k+1), (p:ℝ)*t ≤ mass (rescale g i.val) ∧
      mass (rescale g i.val) ≤ 4*((p:ℝ)*t) := by
  let n := (p:ℝ)*t
  have hl : 1 ≤ n := by unfold n; exact_mod_cast Nat.mul_pos hp ht
  have hu : n ≤ 2^k := by unfold n; exact_mod_cast hn
  have h1 : 1 ≤ mass g*n := one_le_mul_of_one_le_of_one_le hlo hl
  have h2 : mass g*n ≤ ((2:ℝ)^(6*k))^2 := by
    have hn0 : 0 ≤ n := by linarith
    calc
      _ ≤ n*(2*2^(4*k))^2*n := mul_le_mul_of_nonneg_right hhi hn0
      _ = (n*(2*2^(4*k)))^2 := by ring
      _ ≤ ((2:ℝ)^k*(2*2^(4*k)))^2 := by gcongr
      _ ≤ _ := by
        rw [← pow_succ',←pow_add]
        gcongr
        · norm_num
        · omega
  obtain ⟨i,hi,hj⟩ := Mixing.scale_index (6*k) (by norm_num : (1:ℝ) ≤ 2) h1 h2
  rw [show (2:ℝ)^2 = 4 by norm_num] at hj
  have he : mass (rescale g i.val) = mass g*n^2 / (2^i.val:ℝ)^2 := by
    unfold mass rescale n
    simp only [div_pow,mul_pow,←sum_div,←sum_mul]
  change ∃ i : Fin (6*k+1), n ≤ mass (rescale g i.val) ∧ mass (rescale g i.val) ≤ 4*n
  have hn0 : 0 < n := by linarith
  refine ⟨i,?_⟩
  rw [he,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hi hn0.le, mul_le_mul_of_nonneg_right hj hn0.le]

abbrev FullInner (p t a d k : ℕ) :=
  (Fin p → Fin (2^(9*k)+1)) × (Fin (6*k+1) → Inner p t a d)
abbrev FullOuter (p t b k : ℕ) := Fin (6*k+1) → Outer p t b

theorem block (hp : 0 < p) (ht : 2 ≤ t) (hd : p ≤ t*d) (hk : 1 ≤ k) (hn : p*t ≤ 2^k)
    (hs : Selector.Scores p a b ((16:ℝ)*t^4)⁻¹) :
    ∃ (I : Vec p t → FullInner p t a d k) (O : Vec p t → FullOuter p t b k),
      ∀ x y z w g : Vec p t, integral x k → integral y k → integral z k →
      (∀ j, y j = x j + g j) → (∀ j, z j = y j + g j) → (∀ j, w j = z j + g j) →
      I y = I z → O x = O w → ∀ i, g i = 0 := by
  obtain ⟨I,O,hIO⟩ := one_scale hp ht hd hs
  have ht' : t ≤ 2^k := (Nat.le_mul_of_pos_left _ hp).trans hn
  refine ⟨fun v => (header k v,fun i => I (rescale v i.val)),
    fun v i => O (rescale v i.val), fun x y z w g hx hy hz h1 h2 h3 hI hO => ?_⟩
  by_contra! hne
  obtain ⟨hl,hu⟩ := step_bounds x y g hx hy h1 hne
  obtain ⟨i,hi,hi'⟩ := active_scale g hp (by omega) hk hn hl hu
  have hlin (v w : Vec p t) (hw : ∀ j, w j = v j+g j) (j) :
      rescale w i.val j = rescale v i.val j + rescale g i.val j := by
    unfold rescale; rw [hw]; ring
  apply hIO _ _ _ _ _ hi hi' (hlin _ _ h1) (hlin _ _ h2) (hlin _ _ h3) _
    (congrFun (congrArg Prod.snd hI) i) (congrFun hO i)
  intro j
  have hq : header k y j = header k z j := congrFun (congrArg Prod.fst hI) j
  have he : sq y j = sq z j := by rw [←header_spec hy ht',←header_spec hz ht',hq]
  unfold sq rescale at *
  simp only [div_pow,mul_pow,←sum_div,←sum_mul,he]

end TruthMines.Results.ProgressionColors
