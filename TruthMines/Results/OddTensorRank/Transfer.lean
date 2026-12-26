module

public import TruthMines.Results.OddTensorRank.Format
public import TruthMines.Results.OddTensorRank.Spread
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.PriceImage
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Copy.Cost
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.FlatLaw
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Triangle

/-!
# From a geometric median to asymptotic tensor rank

Embed every local alphabet into a common alphabet of size `d` and send each
index from a common site in the CAT(0) hull. The spectral comparison with a
diagonal tensor is performed after passing to an infinite extension field.
The power comparison theorem brings the decompositions back to the original
field, including in positive characteristic.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel CAT TensorPrice TensorRate Tensor
open TensorRate.TensorClass Filter
open scoped Topology

namespace TruthMines.OddTensorRank

variable {K S : Type} [Field K] [Fintype S] {A : S → Type} [∀ i, Fintype (A i)]
  {m d : ℕ}

private theorem relay_array {X : Type} (p : Price K X) (x : S → X) (y : X)
    (T : (∀ i, A i) → K) (hd : 0 < d) (size : ∀ i, Fintype.card (A i) ≤ d) :
    p (Obj.map x (array T).obj) ≤ (∑ i, p.d (x i) y) * bits (Fin d) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let c (i : S) : A i ↪ Fin d := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa using size i))
  have hl (i : S) : (array T).lay.At i (fun u => c i (u i)) :=
    fun _ _ e => congrArg (c i) (e i rfl)
  have h := p.relay_cost T ((array T).lay.map (fun _ => y)) ((array T).lay.map x)
    (fun i u => c i (u i)) x (fun _ => y) (fun i => (hl i).map _) (fun i => (hl i).map _)
    (fun u v e => funext (fun i => (c i).injective (e i)))
  change _ ≤ p (Obj.map (fun _ => y) (array T).obj) + _ at h
  rw [p.colocate, zero_add] at h
  exact h

theorem array_bound [Infinite K] (hp : ∀ {X : Type} (p : Price K X), PairBound p)
    (hm : 0 < m) (hcard : Fintype.card S = 2 * m + 1)
    (T : (∀ i, A i) → K) (hd : 0 < d) (size : ∀ i, Fintype.card (A i) ≤ d)
    (p : Price K S) (hw : p.width id = 1) :
    p (array T).obj ≤ ((m : ℝ) + 27 / m) * bits (Fin d) := by
  let _ := PriceHull.of_prerequisites
  let _ := LabelCopyBound.of_prerequisites
  have law : FlatLaw := FlatLaw.of_prerequisites JointConvexity.of_prerequisites
    TriangleWidthLaw.of_prerequisites
  obtain ⟨X, _, _, _, q, x, e, rfl⟩ := PriceHull.hull p
  rw [Price.width_pull, Function.comp_id] at hw
  obtain ⟨y, hy⟩ := star law hm hcard q e (hp q) x hw.le
  rw [Price.pull_apply]
  refine (relay_array q x y T hd size).trans (mul_le_mul_of_nonneg_right ?_ (bits_nonneg _))
  rwa [e]

private theorem compare_power [Nonempty S] {F : Type} [Field F] [Infinite F]
    (hp : ∀ {X : Type} (p : Price F X), PairBound p)
    (hm : 0 < m) (hcard : Fintype.card S = 2 * m + 1)
    (T : (∀ i, A i) → K) (hT : T ≠ 0) (hd : 0 < d) (size : ∀ i, Fintype.card (A i) ≤ d)
    (σ : K →+* F) :
    AsymptoticOrder {Obj.base σ ((array T).obj ^ m)}
      {Obj.base σ (Raw.label K (@id S) (Fin (d ^ (m ^ 2 + 27)))).obj} := by
  have : Nonempty (Fin (d ^ (m ^ 2 + 27))) :=
    Fin.pos_iff_nonempty.mp (by positivity)
  have hx : (array T).obj ≠ 0 := Raw.obj_ne.mpr hT
  have hy := Raw.label_ne K (@id S) (Fin (d ^ (m ^ 2 + 27)))
  apply Full.exchange (base_ne σ (pow_ne_zero m hx)) (base_ne σ hy)
  intro p hw
  rw [p.ρ_of (base_ne σ (pow_ne_zero m hx)), p.ρ_of (base_ne σ hy),
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2), map_pow, p.pow,
    ← Raw.base_obj, ← Raw.base_obj, Raw.base_label, p.label, hw, one_mul]
  have h := array_bound hp hm hcard (fun x => σ (T x)) hd size p hw
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)).trans_eq ?_
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp only [bits, Nat.card_fin, Nat.cast_pow, Real.logb_pow, Nat.cast_add, Nat.cast_ofNat]
  field_simp

private theorem rank_eventually [Nonempty S] (T : (∀ i, A i) → K)
    {F : Type} [Field F] (σ : K →+* F) (nf : ¬ NumberField F)
    {b : ℕ} (hb : 0 < b)
    (h : AsymptoticOrder {Obj.base σ ((array T).obj ^ m)}
      {Obj.base σ (Raw.label K (@id S) (Fin b)).obj})
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (powerRank T (m * n) : ℝ) ≤ ((2 : ℝ)^ε * b)^n := by
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
  have hy := Raw.label_ne K (@id S) (Fin b)
  filter_upwards [PowerComparison.powers σ nf hy h ε he] with n hn
  obtain ⟨k, hk, hr⟩ := hn
  have r : powerRank T (m * n) ≤ k * b ^ n := by
    rw [powerRank_eq, pow_mul, rank_iff, tensorClass_pow, Nat.cast_mul, Nat.cast_pow]
    rwa [diag_fin] at hr
  rw [mul_pow]
  exact (Nat.cast_le.mpr r).trans (by push_cast; gcongr)

omit [∀ i, Fintype (A i)] in
theorem asymptoticRank_le_root (T : (∀ i, A i) → K) (n : ℕ) (hn : 0 < n) :
    asymptoticRank T ≤ (powerRank T n : ℝ) ^ (1 / (n : ℝ)) := by
  refine ciInf_le (f := fun k : ℕ+ => (powerRank T k : ℝ) ^ (1 / (k : ℝ))) ?_ ⟨n, hn⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  positivity

omit [∀ i, Fintype (A i)] in
private theorem limit_bound (T : (∀ i, A i) → K) (hm : 0 < m) {b : ℕ} (hb : 0 < b)
    (h : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, (powerRank T (m * n) : ℝ) ≤ ((2 : ℝ) ^ ε * b) ^ n) :
    asymptoticRank T ≤ (b : ℝ) ^ (1 / (m : ℝ)) := by
  have hc : Continuous (fun ε : ℝ => ((2 : ℝ) ^ ε * b) ^ (1 / (m : ℝ))) := by fun_prop
  have hlim := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  rw [ContinuousWithinAt, Real.rpow_zero, one_mul] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨n, hn, hle⟩ := ((eventually_gt_atTop 0).and (h ε he)).exists
  refine (asymptoticRank_le_root T _ (Nat.mul_pos hm hn)).trans ?_
  refine (Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ 1 / (↑(m * n) : ℝ))).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity)]
  congr 1
  push_cast
  field_simp

theorem of_pair_bound
    (hp : ∀ {F X : Type} [Field F] [Infinite F] (p : Price F X), PairBound p)
    (hm : 0 < m) (hcard : Fintype.card S = 2 * m + 1)
    (T : (∀ i, A i) → K) (hd : 0 < d) (size : ∀ i, Fintype.card (A i) ≤ d) :
    asymptoticRank T ≤ (d : ℝ) ^ ((m : ℝ) + 27 / m) := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  by_cases ht : T = 0
  · have h : powerRank T 1 ≤ 0 := by
      exact (powerRank_le_iff T 1 0).mpr ⟨fun i => Fin.elim0 i, by simp [ht]⟩
    refine (asymptoticRank_le_root T 1 one_pos).trans ?_
    simp only [Nat.eq_zero_of_le_zero h, Nat.cast_zero, Nat.cast_one, div_one, Real.rpow_one]
    positivity
  obtain ⟨F, _, σ, nf, inf⟩ := exists_big K
  have h := compare_power hp hm hcard T ht hd size σ
  have b : 0 < d ^ (m ^ 2 + 27) := by positivity
  refine (limit_bound T hm b (fun _ => rank_eventually T σ nf b h)).trans_eq ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg d)]
  congr 1
  push_cast
  field_simp

end TruthMines.OddTensorRank
