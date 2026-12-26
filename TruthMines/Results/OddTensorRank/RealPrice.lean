module

public import TruthMines.Results.OddTensorRank.Main
import all TruthMines.Results.OddTensorRank.Transfer

/-!
# Separate local dimensions and a real price bound

For an arbitrary format, contraction at the common center gives one wire
of the appropriate dimension per site. In the converse step, compare the
`m`th power to a binary diagonal of length `⌈m U⌉` bits. Rounding then has
vanishing cost per copy. This allows an arbitrary real upper bound `U`.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel CAT TensorPrice TensorRate Tensor
open TensorRate.TensorClass Filter
open scoped Topology Classical

namespace TruthMines.OddTensorRank

variable {K S : Type} [Field K] [Fintype S] {A : S → Type} [∀ i, Fintype (A i)]

theorem relay_separate {X : Type} (p : Price K X) (x : S → X) (y : X)
    [∀ i, Nonempty (A i)] (T : (∀ i, A i) → K) :
    p (Obj.map x (array T).obj) ≤ ∑ i, p.d (x i) y * Real.logb 2 (Fintype.card (A i)) := by
  let W := fun i => Raw.edge K (x i) y (A i)
  let L := (array T).lay.map x
  let M := Layout.atom y (∀ i, A i)
  let join (v : (∀ i, A i) × (∀ i, A i)) : (Raw.pi W).X := fun i => (v.1 i,v.2 i)
  have local_map : (L.prod M).Local (Raw.pi W).lay join := by
    intro s u v h i
    constructor
    · rintro rfl
      exact h.1 i rfl i rfl
    · rintro rfl
      exact congrFun (h.2 rfl) i
  have act : (L.prod M).At y (fun v => T v.2) := fun _ _ h => congrArg T (h.2 rfl)
  have eq (u v : ∀ i, A i) :
      (Raw.pi W).val (join (u,v)) = if u = v then 1 else 0 := by
    change (∏ i, if u i = v i then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [funext_iff]
  have h : (Raw.pi W).obj.Res (Obj.map x (array T).obj) := by
    rw [← Raw.map_obj,Obj.res_obj]
    change (Raw.pi W).lay.Res (Raw.pi W).val L T
    have h := Layout.res_pull_contract (Raw.pi W).val local_map act.pure
    dsimp only at eq
    simp only [eq] at h
    simpa using h
  refine (p.res h).trans ?_
  rw [Raw.pi_obj]
  refine (p.prod_le _ _).trans_eq ?_
  simp only [W,p.edge,bits,Nat.card_eq_fintype_card]

variable [Nonempty S]

omit [Nonempty S] in
private theorem compare_bits (T : (∀ i, A i) → K) (hT : T ≠ 0) {U : ℝ}
    {F : Type} [Field F] [Infinite F] (σ : K →+* F)
    (bound : ∀ p : Price F S, p.width id = 1 → p (array (fun x => σ (T x))).obj ≤ U)
    (m : ℕ) :
    AsymptoticOrder {Obj.base σ ((array T).obj ^ m)}
      {Obj.base σ (Raw.label K (@id S) (Fin (2 ^ ⌈m * U⌉₊))).obj} := by
  let b := 2 ^ ⌈m * U⌉₊
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp (by unfold b; positivity)
  have hx : (array T).obj ≠ 0 := Raw.obj_ne.mpr hT
  have hy := Raw.label_ne K (@id S) (Fin b)
  apply Full.exchange (base_ne σ (pow_ne_zero m hx)) (base_ne σ hy)
  intro p hw
  rw [p.ρ_of (base_ne σ (pow_ne_zero m hx)),p.ρ_of (base_ne σ hy),
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2),map_pow,p.pow,
    ← Raw.base_obj,← Raw.base_obj,Raw.base_label,p.label,hw,one_mul]
  refine (mul_le_mul_of_nonneg_left (bound p hw) (Nat.cast_nonneg m)).trans ?_
  simp only [bits,Nat.card_fin,b,Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one]
  exact Nat.le_ceil ((m:ℝ) * U)

private theorem round_price (R U : ℝ) (hu : 0 ≤ U)
    (b : ∀ m : ℕ, 0 < m → R ≤ ((2 ^ ⌈m * U⌉₊ : ℕ) : ℝ) ^ (1 / (m : ℝ))) :
    R ≤ (2:ℝ) ^ U := by
  have hc : Continuous (fun ε : ℝ => (2:ℝ) ^ (U+ε)) := by fun_prop
  have hlim := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  rw [ContinuousWithinAt,add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have mp : (0:ℝ) < m := (by positivity : 0 < 1/ε).trans hm
  refine (b m (Nat.cast_pos.mp mp)).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ mp]
  linarith only [Nat.ceil_lt_add_one (mul_nonneg mp.le hu),(div_lt_iff₀ he).mp hm]

theorem rank_of_prices (T : (∀ i, A i) → K) {U : ℝ} (hU : 0 ≤ U)
    (bound : ∀ {F : Type} [Field F] [Infinite F] (σ : K →+* F) (p : Price F S),
      p.width id = 1 → p (array (fun x => σ (T x))).obj ≤ U) :
    asymptoticRank T ≤ (2:ℝ) ^ U := by
  by_cases ht : T = 0
  · have h : powerRank T 1 ≤ 0 := by
      exact (powerRank_le_iff T 1 0).mpr ⟨fun i => Fin.elim0 i, by simp [ht]⟩
    refine (asymptoticRank_le_root T 1 one_pos).trans ?_
    simp only [Nat.eq_zero_of_le_zero h, Nat.cast_zero, Nat.cast_one, div_one, Real.rpow_one]
    positivity
  obtain ⟨F, _, σ, nf, inf⟩ := exists_big K
  refine round_price _ _ hU fun m hm => ?_
  have h := compare_bits T ht σ (bound σ) m
  have hb : 0 < 2 ^ ⌈m * U⌉₊ := by positivity
  exact limit_bound T hm hb (fun _ => rank_eventually T σ nf hb h)

end TruthMines.OddTensorRank
