module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Results.SidonDistinctDistanceConstant.SidonDefs

/-!
# Discrete Refined Lindström Difference Inequality and Telescoping Tail Bounds

For a finite positive Sidon set `F ⊆ ℕ⁺` of cardinality `k` with elements
`1 ≤ s₀ < s₁ < ⋯ < s_{k-1}`, Bernt Lindström (*J. Number Theory* 1, 1969, pp. 410–413) bounded
`k` in terms of `s_{k-1}` by comparing the sum of all differences `s_{i+j} - s_i` of order
`1 ≤ j ≤ r` against the sum of the first `T = ∑_{j=1}^r (k - j)` positive integers.

Instead of relaxing to real square and fourth roots (`k < √m + m^{1/4} + 1/2`), we retain the
exact discrete telescoping identity together with the recursive binomial span bound
`u(u + 1) / 2 ≤ s_u - s₀` and `v(v + 1) / 2 ≤ s_{k-1} - s_{k-1-v}` on the boundary prefixes and
suffixes. This yields the pure integer **Master Discrete Lindström Inequality** for every order
parameter `1 ≤ r < k`:
`6 T (T + 1) + (r - 1) r (r + 1) (r + 2) ≤ 6 r (r + 1) (s_{k-1} - s₀)`,
where `T = r k - r (r + 1) / 2`.

From this single integer inequality we derive:
1. the sharp computable elementwise lower bound `lindstromLower (i + 1) ≤ elemAt F i`,
2. the shifted post-cutoff bound `cutoff + lindstromLower (i + 1 - kLow) ≤ elemAt F i` for all
   indices `i ≥ kLow = |F ∩ [1, cutoff]|`, and
3. a pure rational telescoping bound on `∑ 1 / s_i` over arbitrary index blocks via fixed odd
   order parameters `r = 2 h - 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SidonDistinctDistanceConstant

/-- The `i`-th element (`0`-indexed) of `F` in strictly increasing order, or `0` if `i ≥ F.card`. -/
def elemAt (F : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < F.card then F.orderEmbOfFin rfl ⟨i, h⟩ else 0

theorem elemAt_mem {F : Finset ℕ} {i : ℕ} (hi : i < F.card) : elemAt F i ∈ F := by
  simp only [elemAt, hi, ↓reduceDIte]
  exact F.orderEmbOfFin_mem rfl ⟨i, hi⟩

theorem elemAt_pos {F : Finset ℕ} (hF : IsPositiveSidonFinset F) {i : ℕ} (hi : i < F.card) :
    1 ≤ elemAt F i :=
  hF.1 _ (elemAt_mem hi)

theorem elemAt_strictMono {F : Finset ℕ} {i j : ℕ} (hij : i < j) (hj : j < F.card) :
    elemAt F i < elemAt F j := by
  have hi : i < F.card := Nat.lt_trans hij hj
  simp only [elemAt, hi, hj, ↓reduceDIte]
  exact (F.orderEmbOfFin rfl).strictMono hij

theorem elemAt_mono {F : Finset ℕ} {i j : ℕ} (hij : i ≤ j) (hj : j < F.card) :
    elemAt F i ≤ elemAt F j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (elemAt_strictMono hlt hj)

theorem le_elemAt_last {F : Finset ℕ} {x : ℕ} (hx : x ∈ F) :
    x ≤ elemAt F (F.card - 1) := by
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hlast_lt : F.card - 1 < F.card := Nat.sub_lt hpos Nat.one_pos
  have hmem_range : x ∈ Set.range (F.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  rcases hmem_range with ⟨idx, rfl⟩
  have hle : idx.1 ≤ F.card - 1 := Nat.le_sub_one_of_lt idx.2
  have heq : (F.orderEmbOfFin rfl) idx = elemAt F idx.1 := by
    simp [elemAt, idx.2]
  rw [heq]
  exact elemAt_mono hle hlast_lt

/-- Any finite set `B` of positive natural numbers has sum at least `B.card * (B.card + 1) / 2`. -/
theorem sum_pos_finset_ge_triangular :
    ∀ (n : ℕ) (B : Finset ℕ), B.card = n → (∀ y ∈ B, 1 ≤ y) →
      n * (n + 1) ≤ 2 * ∑ y ∈ B, y
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, B, hcard, hpos => by
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    let top := B.max' hne
    have htop_mem : top ∈ B := Finset.max'_mem B hne
    have hsub : B ⊆ Finset.Icc 1 top := by
      intro y hy
      exact Finset.mem_Icc.mpr ⟨hpos y hy, Finset.le_max' B y hy⟩
    have hcard_le : n + 1 ≤ top := by
      have hle := Finset.card_le_card hsub
      rw [hcard, Nat.card_Icc] at hle
      omega
    let rest := B.erase top
    have hrest_card : rest.card = n := by
      rw [Finset.card_erase_of_mem htop_mem, hcard]
      rfl
    have hrest_pos : ∀ y ∈ rest, 1 ≤ y := fun y hy => hpos y (Finset.mem_of_mem_erase hy)
    have ih := sum_pos_finset_ge_triangular n rest hrest_card hrest_pos
    have hsum : (∑ y ∈ rest, y) + top = ∑ y ∈ B, y := Finset.sum_erase_add B (fun y => y) htop_mem
    nlinarith

/-- Any function `g : α → ℕ` that is injective and positive on `A : Finset α` has sum at least
`A.card * (A.card + 1) / 2`. -/
theorem sum_inj_pos_ge_triangular {α : Type*} (A : Finset α) (g : α → ℕ)
    (hinj : Set.InjOn g (A : Set α)) (hpos : ∀ x ∈ A, 1 ≤ g x) :
    A.card * (A.card + 1) ≤ 2 * ∑ x ∈ A, g x := by
  classical
  let B := A.image g
  have hB_card : B.card = A.card := Finset.card_image_of_injOn hinj
  have hB_pos : ∀ y ∈ B, 1 ≤ y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hpos x hx
  have hB_sum : ∑ y ∈ B, y = ∑ x ∈ A, g x :=
    Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)
  have htri := sum_pos_finset_ge_triangular A.card B hB_card hB_pos
  omega

private theorem two_mul_sum_range_succ :
    ∀ m : ℕ, 2 * ∑ d ∈ Finset.range m, (d + 1) = m * (m + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, Nat.mul_add, two_mul_sum_range_succ m]
    ring

/-- The span between `elemAt F u` and `elemAt F (u + m)` in a Sidon set is at least `m(m + 1) / 2`. -/
theorem binomial_span_le_elemAt {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {u m : ℕ} (hum : u + m < F.card) :
    m * (m + 1) / 2 ≤ elemAt F (u + m) - elemAt F u := by
  let pairs := (Finset.range m).sigma (fun d => Finset.range (d + 1))
  let diffMap : (Σ _ : ℕ, ℕ) → ℕ := fun p => elemAt F (u + p.1 + 1) - elemAt F (u + p.2)
  have hpairs_card : 2 * pairs.card = m * (m + 1) := by
    simp only [pairs, Finset.card_sigma]
    simpa using two_mul_sum_range_succ m
  have hinj : Set.InjOn diffMap (pairs : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq heq
    simp only [pairs, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp hq
    have hp_lt : u + p.2 < u + p.1 + 1 := by omega
    have hq_lt : u + q.2 < u + q.1 + 1 := by omega
    have hp_hi : u + p.1 + 1 < F.card := by omega
    have hq_hi : u + q.1 + 1 < F.card := by omega
    have hdiff_eq := diff_inj_of_isPositiveSidonSet hF
      (elemAt_mem (Nat.lt_trans hp_lt hp_hi)) (elemAt_mem hp_hi)
      (elemAt_mem (Nat.lt_trans hq_lt hq_hi)) (elemAt_mem hq_hi)
      (elemAt_strictMono hp_lt hp_hi) (elemAt_strictMono hq_lt hq_hi) heq
    have hfst : elemAt F (u + p.1 + 1) = elemAt F (u + q.1 + 1) := hdiff_eq.2
    have hsnd : elemAt F (u + p.2) = elemAt F (u + q.2) := hdiff_eq.1
    have eq_p : p.1 = q.1 := by
      rcases lt_trichotomy p.1 q.1 with hlt | h | hgt
      · exact absurd hfst (ne_of_lt (elemAt_strictMono (by omega) hq_hi))
      · exact h
      · exact absurd hfst (ne_of_gt (elemAt_strictMono (by omega) hp_hi))
    have eq_c : p.2 = q.2 := by
      rcases lt_trichotomy p.2 q.2 with hlt | h | hgt
      · exact absurd hsnd (ne_of_lt (elemAt_strictMono (by omega) (Nat.lt_trans hq_lt hq_hi)))
      · exact h
      · exact absurd hsnd (ne_of_gt (elemAt_strictMono (by omega) (Nat.lt_trans hp_lt hp_hi)))
    cases p
    cases q
    simp_all
  have himg_sub : pairs.image diffMap ⊆ Finset.Icc 1 (elemAt F (u + m) - elemAt F u) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
    simp only [pairs, Finset.mem_sigma, Finset.mem_range] at hp
    have hp_lt : u + p.2 < u + p.1 + 1 := by omega
    have hp_hi : u + p.1 + 1 ≤ u + m := by omega
    have hlo : elemAt F u ≤ elemAt F (u + p.2) :=
      elemAt_mono (by omega) (Nat.lt_of_lt_of_le hp_lt (Nat.le_of_lt (by omega)))
    have hmid : elemAt F (u + p.2) < elemAt F (u + p.1 + 1) :=
      elemAt_strictMono hp_lt (Nat.lt_of_le_of_lt hp_hi hum)
    have hhi : elemAt F (u + p.1 + 1) ≤ elemAt F (u + m) := elemAt_mono hp_hi hum
    dsimp only [diffMap]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard_le := Finset.card_le_card himg_sub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard_le
  omega

private theorem two_mul_half_pair_prod :
    ∀ v : ℕ, 2 * (v * (v + 1) / 2) = v * (v + 1)
  | 0 => by simp
  | v + 1 => by
    have hsplit : (v + 1) * (v + 1 + 1) = v * (v + 1) + 2 * (v + 1) := by ring
    rw [hsplit, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.mul_add, two_mul_half_pair_prod v]

private theorem two_mul_sum_sub_range :
    ∀ (k r : ℕ), r ≤ k → 2 * ∑ j ∈ Finset.range r, (k - 1 - j) = 2 * r * k - r * (r + 1)
  | _, 0, _ => by simp
  | k, r + 1, hr => by
    have hr_le : r ≤ k := Nat.le_of_succ_le hr
    rw [Finset.sum_range_succ, Nat.mul_add, two_mul_sum_sub_range k r hr_le]
    have hmul : r * (r + 1) ≤ 2 * r * k := by
      calc
        r * (r + 1) ≤ r * (2 * k) := Nat.mul_le_mul_left r (by omega)
        _ = 2 * r * k := by ring
    have hmul' : (r + 1) * (r + 2) ≤ 2 * (r + 1) * k := by
      calc
        (r + 1) * (r + 2) ≤ (r + 1) * (2 * k) := Nat.mul_le_mul_left (r + 1) (by omega)
        _ = 2 * (r + 1) * k := by ring
    have hk_pos : 1 ≤ k := by omega
    have hr_sub : r ≤ k - 1 := by omega
    zify [hmul, hmul', hk_pos, hr_sub]
    ring

private theorem three_mul_sum_pair_prod :
    ∀ j : ℕ, 3 * ∑ v ∈ Finset.range (j + 1), v * (v + 1) = j * (j + 1) * (j + 2)
  | 0 => by simp
  | j + 1 => by
    rw [Finset.sum_range_succ, Nat.mul_add, three_mul_sum_pair_prod j]
    ring

private theorem two_mul_sum_succ_range :
    ∀ r : ℕ, 2 * ∑ j ∈ Finset.range r, (j + 1) = r * (r + 1) :=
  two_mul_sum_range_succ

private theorem four_mul_sum_triple_prod :
    ∀ r : ℕ, 4 * ∑ j ∈ Finset.range r, j * (j + 1) * (j + 2) = (r - 1) * r * (r + 1) * (r + 2)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, Nat.mul_add, four_mul_sum_triple_prod r]
    cases r with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private theorem sum_shift_sub_telescoping (f : ℕ → ℤ) (j : ℕ) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (f (i + j) - f i) = ∑ u ∈ Finset.range j, (f (n + u) - f u)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_shift_sub_telescoping f j n]
    have htop : (∑ u ∈ Finset.range j, f (n + u)) + f (n + j) =
        ∑ u ∈ Finset.range (j + 1), f (n + u) :=
      (Finset.sum_range_succ (fun u => f (n + u)) j).symm
    have hbot : ∑ u ∈ Finset.range (j + 1), f (n + u) =
        (∑ u ∈ Finset.range j, f (n + 1 + u)) + f n := by
      rw [Finset.sum_range_succ' (fun u => f (n + u)) j]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      ring_nf
    simp only [Finset.sum_sub_distrib] at *
    linarith

/-- **Master Discrete Lindström Inequality**:
For any positive Sidon `Finset F` of cardinality `k` and any order cutoff `1 ≤ r < k`,
let `T = r * k - r * (r + 1) / 2`. Then
`6 * T * (T + 1) + (r - 1) * r * (r + 1) * (r + 2) ≤ 6 * r * (r + 1) * (elemAt F (k - 1) - elemAt F 0)`. -/
theorem master_lindstrom_span_bound {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {r : ℕ} (hr_pos : 1 ≤ r) (hr_lt : r < F.card) :
    let t := r * F.card - r * (r + 1) / 2
    6 * t * (t + 1) + (r - 1) * r * (r + 1) * (r + 2) ≤
      6 * r * (r + 1) * (elemAt F (F.card - 1) - elemAt F 0) := by
  intro t
  let k := F.card
  let ordPairs := (Finset.range r).sigma (fun j => Finset.range (k - 1 - j))
  let diffVal : (Σ _ : ℕ, ℕ) → ℕ := fun p => elemAt F (p.2 + (p.1 + 1)) - elemAt F p.2
  have htwo_half_r : 2 * (r * (r + 1) / 2) = r * (r + 1) := two_mul_half_pair_prod r
  have hcard_eq : ordPairs.card = t := by
    have htwo : 2 * ordPairs.card = 2 * r * k - r * (r + 1) := by
      simp only [ordPairs, Finset.card_sigma, Finset.card_range]
      exact two_mul_sum_sub_range k r (Nat.le_of_lt hr_lt)
    have hrk_assoc : 2 * r * k = 2 * (r * k) := by ring
    rw [hrk_assoc, ← htwo_half_r, ← Nat.mul_sub_left_distrib] at htwo
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) htwo
  have hinj : Set.InjOn diffVal (ordPairs : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq heq
    simp only [ordPairs, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp hq
    have hp_lt : p.2 < p.2 + (p.1 + 1) := by omega
    have hq_lt : q.2 < q.2 + (q.1 + 1) := by omega
    have hp_hi : p.2 + (p.1 + 1) < k := by omega
    have hq_hi : q.2 + (q.1 + 1) < k := by omega
    have hdiff := diff_inj_of_isPositiveSidonSet hF
      (elemAt_mem (Nat.lt_trans hp_lt hp_hi)) (elemAt_mem hp_hi)
      (elemAt_mem (Nat.lt_trans hq_lt hq_hi)) (elemAt_mem hq_hi)
      (elemAt_strictMono hp_lt hp_hi) (elemAt_strictMono hq_lt hq_hi) heq
    have eq_snd : p.2 = q.2 := by
      rcases lt_trichotomy p.2 q.2 with hlt | h | hgt
      · exact absurd hdiff.1 (ne_of_lt (elemAt_strictMono hlt (Nat.lt_trans hq_lt hq_hi)))
      · exact h
      · exact absurd hdiff.1 (ne_of_gt (elemAt_strictMono hgt (Nat.lt_trans hp_lt hp_hi)))
    have eq_top : p.2 + (p.1 + 1) = q.2 + (q.1 + 1) := by
      rcases lt_trichotomy (p.2 + (p.1 + 1)) (q.2 + (q.1 + 1)) with hlt | h | hgt
      · exact absurd hdiff.2 (ne_of_lt (elemAt_strictMono hlt hq_hi))
      · exact h
      · exact absurd hdiff.2 (ne_of_gt (elemAt_strictMono hgt hp_hi))
    have eq_fst : p.1 = q.1 := by omega
    cases p
    cases q
    simp_all
  have hpos : ∀ p ∈ ordPairs, 1 ≤ diffVal p := by
    intro p hp
    simp only [ordPairs, Finset.mem_sigma, Finset.mem_range] at hp
    have hlt : elemAt F p.2 < elemAt F (p.2 + (p.1 + 1)) :=
      elemAt_strictMono (by omega) (by omega)
    dsimp only [diffVal]
    omega
  have hlower : t * (t + 1) ≤ 2 * ∑ p ∈ ordPairs, diffVal p := by
    rw [← hcard_eq]
    exact sum_inj_pos_ge_triangular ordPairs diffVal hinj hpos
  let f : ℕ → ℤ := fun u => (elemAt F u : ℤ)
  let spanZ : ℤ := f (k - 1) - f 0
  have hrow_bound : ∀ j ∈ Finset.range r,
      3 * (∑ i ∈ Finset.range (k - 1 - j), ((elemAt F (i + (j + 1)) - elemAt F i : ℕ) : ℤ)) ≤
        3 * ((j + 1 : ℕ) : ℤ) * spanZ - ((j * (j + 1) * (j + 2) : ℕ) : ℤ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hcast_sum :
        ∑ i ∈ Finset.range (k - 1 - j), ((elemAt F (i + (j + 1)) - elemAt F i : ℕ) : ℤ) =
          ∑ i ∈ Finset.range (k - 1 - j), (f (i + (j + 1)) - f i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hle : elemAt F i ≤ elemAt F (i + (j + 1)) :=
        elemAt_mono (by omega) (by omega)
      simp [f, Nat.cast_sub hle]
    rw [hcast_sum, sum_shift_sub_telescoping f (j + 1) (k - 1 - j)]
    rw [Finset.sum_sub_distrib]
    have hrefl : ∑ u ∈ Finset.range (j + 1), f (k - 1 - j + u) =
        ∑ v ∈ Finset.range (j + 1), f (k - 1 - v) := by
      rw [← Finset.sum_range_reflect (fun u => f (k - 1 - j + u)) (j + 1)]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_range] at hv
      congr 1
      omega
    rw [hrefl, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ v ∈ Finset.range (j + 1),
        f (k - 1 - v) - f v ≤ spanZ - ((v * (v + 1) : ℕ) : ℤ) := by
      intro v hv
      rw [Finset.mem_range] at hv
      have hlo_nat : v * (v + 1) / 2 ≤ elemAt F v - elemAt F 0 := by
        simpa using binomial_span_le_elemAt hF (u := 0) (m := v) (by omega)
      have hhi_nat : v * (v + 1) / 2 ≤ elemAt F (k - 1) - elemAt F (k - 1 - v) := by
        have hidx : (k - 1 - v) + v = k - 1 := by omega
        have hraw := binomial_span_le_elemAt hF (u := k - 1 - v) (m := v) (by omega)
        simpa [hidx] using hraw
      have hlo_le : elemAt F 0 ≤ elemAt F v := elemAt_mono (Nat.zero_le _) (by omega)
      have hhi_le : elemAt F (k - 1 - v) ≤ elemAt F (k - 1) := elemAt_mono (by omega) (by omega)
      have htwo_v := two_mul_half_pair_prod v
      have hlo_z : ((v * (v + 1) / 2 : ℕ) : ℤ) ≤ f v - f 0 := by
        have hcast : ((elemAt F v - elemAt F 0 : ℕ) : ℤ) = f v - f 0 := by
          simp [f, Nat.cast_sub hlo_le]
        rw [← hcast]
        exact_mod_cast hlo_nat
      have hhi_z : ((v * (v + 1) / 2 : ℕ) : ℤ) ≤ f (k - 1) - f (k - 1 - v) := by
        have hcast : ((elemAt F (k - 1) - elemAt F (k - 1 - v) : ℕ) : ℤ) =
            f (k - 1) - f (k - 1 - v) := by
          simp [f, Nat.cast_sub hhi_le]
        rw [← hcast]
        exact_mod_cast hhi_nat
      have htwo_z : ((v * (v + 1) : ℕ) : ℤ) = (2 : ℤ) * ((v * (v + 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast htwo_v.symm
      dsimp only [spanZ]
      linarith
    have hsum_one :
        ∑ v ∈ Finset.range (j + 1), (f (k - 1 - v) - f v) ≤
          ((j + 1 : ℕ) : ℤ) * spanZ -
            ∑ v ∈ Finset.range (j + 1), ((v * (v + 1) : ℕ) : ℤ) := by
      calc
        ∑ v ∈ Finset.range (j + 1), (f (k - 1 - v) - f v) ≤
            ∑ v ∈ Finset.range (j + 1), (spanZ - ((v * (v + 1) : ℕ) : ℤ)) :=
            Finset.sum_le_sum hterm_le
        _ = ((j + 1 : ℕ) : ℤ) * spanZ -
              ∑ v ∈ Finset.range (j + 1), ((v * (v + 1) : ℕ) : ℤ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpair_z : ((3 : ℤ) * ∑ v ∈ Finset.range (j + 1), ((v * (v + 1) : ℕ) : ℤ)) =
        ((j * (j + 1) * (j + 2) : ℕ) : ℤ) := by
      exact_mod_cast three_mul_sum_pair_prod j
    have hspan_three : 3 * ((j + 1 : ℕ) : ℤ) * spanZ = 3 * (((j + 1 : ℕ) : ℤ) * spanZ) := by ring
    rw [hspan_three]
    linarith
  have htotal_z :
      12 * ((∑ p ∈ ordPairs, diffVal p : ℕ) : ℤ) ≤
        6 * ((r * (r + 1) : ℕ) : ℤ) * spanZ -
          (((r - 1) * r * (r + 1) * (r + 2) : ℕ) : ℤ) := by
    have hsigma : ((∑ p ∈ ordPairs, diffVal p : ℕ) : ℤ) =
        ∑ j ∈ Finset.range r,
          ∑ i ∈ Finset.range (k - 1 - j), ((elemAt F (i + (j + 1)) - elemAt F i : ℕ) : ℤ) := by
      simp only [ordPairs, diffVal, Finset.sum_sigma, Nat.cast_sum]
    rw [hsigma]
    have hsum_rows := Finset.sum_le_sum hrow_bound
    rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_rows
    have hlin_j : ∑ j ∈ Finset.range r, (3 * ((j + 1 : ℕ) : ℤ) * spanZ) =
        3 * (∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℤ)) * spanZ := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have hsum_j_z : (2 : ℤ) * (∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℤ)) =
        ((r * (r + 1) : ℕ) : ℤ) := by
      exact_mod_cast two_mul_sum_succ_range r
    have hsum_j_span :
        2 * (3 * (∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℤ)) * spanZ) =
          3 * (((r * (r + 1) : ℕ) : ℤ) * spanZ) := by
      calc
        2 * (3 * (∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℤ)) * spanZ) =
            3 * ((2 : ℤ) * (∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℤ))) * spanZ := by ring
        _ = 3 * (((r * (r + 1) : ℕ) : ℤ) * spanZ) := by rw [hsum_j_z]; ring
    have hsum_triple_z :
        (4 : ℤ) * (∑ j ∈ Finset.range r, ((j * (j + 1) * (j + 2) : ℕ) : ℤ)) =
          (((r - 1) * r * (r + 1) * (r + 2) : ℕ) : ℤ) := by
      exact_mod_cast four_mul_sum_triple_prod r
    linarith
  have hlower_z : (6 : ℤ) * ((t * (t + 1) : ℕ) : ℤ) ≤
      12 * ((∑ p ∈ ordPairs, diffVal p : ℕ) : ℤ) := by
    have hmul_nat : 6 * (t * (t + 1)) ≤ 12 * ∑ p ∈ ordPairs, diffVal p := by omega
    exact_mod_cast hmul_nat
  have hspan_cast : spanZ = ((elemAt F (k - 1) - elemAt F 0 : ℕ) : ℤ) := by
    have hle : elemAt F 0 ≤ elemAt F (k - 1) := elemAt_mono (Nat.zero_le _) (by omega)
    simp [spanZ, f, Nat.cast_sub hle]
  rw [hspan_cast] at htotal_z
  have hfinal_z :
      ((6 * t * (t + 1) + (r - 1) * r * (r + 1) * (r + 2) : ℕ) : ℤ) ≤
        ((6 * r * (r + 1) * (elemAt F (k - 1) - elemAt F 0) : ℕ) : ℤ) := by
    push_cast at *
    linarith
  exact_mod_cast hfinal_z

/-- Primitive boolean maximum on `ℕ` using `Nat.ble` for fast pure-kernel reduction. -/
def maxNatPure (a b : ℕ) : ℕ := if Nat.ble a b then b else a

private theorem maxNatPure_eq_max (a b : ℕ) : maxNatPure a b = max a b := by
  unfold maxNatPure
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, Nat.max_eq_right h]
  · have hlt : b < a := Nat.lt_of_not_ge h
    have hb : Nat.ble a b = false := by
      cases hble : Nat.ble a b
      · rfl
      · exact False.elim (h (Nat.ble_eq.mp hble))
    simp [hb, Nat.max_eq_left (le_of_lt hlt)]

/-- Order-`r` discrete Lindström lower bound on the maximum element of a `k`-element positive
Sidon set. -/
def lindstromStepBound (k r : ℕ) : ℕ :=
  if Nat.ble 1 r && Nat.blt r k then
    let t := r * k - r * (r + 1) / 2
    let num := 6 * t * (t + 1) + (r - 1) * r * (r + 1) * (r + 2)
    let den := 6 * r * (r + 1)
    1 + (num + den - 1) / den
  else
    1

/-- Primitive structural integer square-root search (`Nat.rec`, pure-kernel reducible). -/
def kernelSqrtLoop (k : ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | rem + 1, cur =>
    if Nat.ble ((cur + 1) * (cur + 1)) k then
      kernelSqrtLoop k rem (cur + 1)
    else
      cur

/-- Pure-kernel reducible `⌊√k⌋` for `k < 16384` (`128` structural steps at most). -/
def kernelSqrt (k : ℕ) : ℕ := kernelSqrtLoop k 128 0

/-- Computable lower bound on the `k`-th element (`1`-indexed) of any positive Sidon set,
combining the binomial bound with `lindstromStepBound` near `√k`. -/
def lindstromLower (k : ℕ) : ℕ :=
  let root := kernelSqrt k
  maxNatPure (1 + k * (k - 1) / 2)
    (maxNatPure (maxNatPure (lindstromStepBound k (root - 1)) (lindstromStepBound k root))
                (maxNatPure (lindstromStepBound k (root + 1)) (lindstromStepBound k (root + 2))))

theorem lindstromLower_pos (k : ℕ) : 1 ≤ lindstromLower k := by
  unfold lindstromLower
  simp only [maxNatPure_eq_max]
  have hbase : 1 ≤ 1 + k * (k - 1) / 2 := Nat.le_add_right 1 _
  exact le_trans hbase (le_max_left _ _)

theorem lindstromStepBound_le_last {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    (hcard : 1 ≤ F.card) (r : ℕ) :
    lindstromStepBound F.card r ≤ elemAt F (F.card - 1) := by
  unfold lindstromStepBound
  split_ifs with hr
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
    have hmaster := master_lindstrom_span_bound hF hr.1 hr.2
    have hzero_pos : 1 ≤ elemAt F 0 := elemAt_pos hF (by omega)
    have hlast_pos : 1 ≤ elemAt F (F.card - 1) := elemAt_pos hF (by omega)
    have hspan_le : elemAt F (F.card - 1) - elemAt F 0 ≤ elemAt F (F.card - 1) - 1 := by omega
    let t := r * F.card - r * (r + 1) / 2
    let num := 6 * t * (t + 1) + (r - 1) * r * (r + 1) * (r + 2)
    let den := 6 * r * (r + 1)
    have hden_pos : 0 < den :=
      Nat.mul_pos (Nat.mul_pos (by omega) hr.1) (by omega)
    have hnum_le : num ≤ den * (elemAt F (F.card - 1) - 1) :=
      le_trans hmaster (Nat.mul_le_mul_left den hspan_le)
    have hdiv_lt : (num + den - 1) / den < (elemAt F (F.card - 1) - 1) + 1 := by
      rw [Nat.div_lt_iff_lt_mul hden_pos]
      calc
        num + den - 1 < den * (elemAt F (F.card - 1) - 1) + den := by omega
        _ = ((elemAt F (F.card - 1) - 1) + 1) * den := by ring
    dsimp only [t, num, den] at hdiv_lt ⊢
    omega
  · exact elemAt_pos hF (by omega)

theorem lindstromLower_le_last {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    (hcard : 1 ≤ F.card) :
    lindstromLower F.card ≤ elemAt F (F.card - 1) := by
  unfold lindstromLower
  simp only [maxNatPure_eq_max]
  have hbin : 1 + F.card * (F.card - 1) / 2 ≤ elemAt F (F.card - 1) := by
    have hraw := binomial_span_le_elemAt hF (u := 0) (m := F.card - 1) (by omega)
    have hzero_pos : 1 ≤ elemAt F 0 := elemAt_pos hF (by omega)
    have hle_ends : elemAt F 0 ≤ elemAt F (F.card - 1) := elemAt_mono (Nat.zero_le _) (by omega)
    have hcomm : F.card * (F.card - 1) = (F.card - 1) * F.card := Nat.mul_comm _ _
    have hidx : F.card - 1 + 1 = F.card := by omega
    rw [Nat.zero_add, hidx] at hraw
    rw [hcomm]
    omega
  refine max_le hbin (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact lindstromStepBound_le_last hF hcard _
  · exact lindstromStepBound_le_last hF hcard _
  · exact lindstromStepBound_le_last hF hcard _
  · exact lindstromStepBound_le_last hF hcard _

/-- For every `i < F.card`, the `i`-th element (`0`-indexed) of a positive Sidon `Finset F` is at
least `lindstromLower (i + 1)`. -/
theorem lindstromLower_le_elemAt {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {i : ℕ} (hi : i < F.card) :
    lindstromLower (i + 1) ≤ elemAt F i := by
  let prefixSet := (Finset.range (i + 1)).image (elemAt F)
  have hsub : prefixSet ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_range] at hu
    exact elemAt_mem (by omega)
  have hinj : Set.InjOn (elemAt F) (Finset.range (i + 1) : Set ℕ) := by
    intro u hu v hv heq
    simp only [Finset.mem_coe, Finset.mem_range] at hu hv
    rcases lt_trichotomy u v with hlt | h | hgt
    · exact absurd heq (ne_of_lt (elemAt_strictMono hlt (by omega)))
    · exact h
    · exact absurd heq (ne_of_gt (elemAt_strictMono hgt (by omega)))
  have hcard : prefixSet.card = i + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsidon_pre : IsPositiveSidonFinset prefixSet := isPositiveSidonFinset_subset hF hsub
  have hle_last := lindstromLower_le_last hsidon_pre (by omega)
  rw [hcard] at hle_last
  have hlast_mem : elemAt prefixSet (prefixSet.card - 1) ∈ prefixSet :=
    elemAt_mem (by omega)
  rcases Finset.mem_image.mp hlast_mem with ⟨u, hu, heq⟩
  rw [Finset.mem_range] at hu
  have hu_le : elemAt F u ≤ elemAt F i := elemAt_mono (by omega) hi
  rw [hcard] at heq
  omega

/-- If `F` has `lowCount = |F ∩ [1, cutoff]|` elements at most `cutoff`, then for every
`lowCount ≤ i < F.card`, `cutoff + lindstromLower (i + 1 - lowCount) ≤ elemAt F i`. -/
theorem shifted_lindstromLower_le_elemAt {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    (cutoff : ℕ) {i : ℕ} (hlow : (F.filter (· ≤ cutoff)).card ≤ i) (hi : i < F.card) :
    cutoff + lindstromLower (i + 1 - (F.filter (· ≤ cutoff)).card) ≤ elemAt F i := by
  let lowCount := (F.filter (· ≤ cutoff)).card
  have hgt_cutoff : ∀ u : ℕ, lowCount ≤ u → u < F.card → cutoff < elemAt F u := by
    intro u hu_lo hu_hi
    by_contra hnot
    rw [not_lt] at hnot
    let smallImg := (Finset.range (u + 1)).image (elemAt F)
    have hsub_filt : smallImg ⊆ F.filter (· ≤ cutoff) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      rw [Finset.mem_range] at hv
      refine Finset.mem_filter.mpr ⟨elemAt_mem (by omega), ?_⟩
      exact le_trans (elemAt_mono (by omega) hu_hi) hnot
    have hinj : Set.InjOn (elemAt F) (Finset.range (u + 1) : Set ℕ) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      rcases lt_trichotomy a b with hlt | h | hgt
      · exact absurd heq (ne_of_lt (elemAt_strictMono hlt (by omega)))
      · exact h
      · exact absurd heq (ne_of_gt (elemAt_strictMono hgt (by omega)))
    have hcard_le := Finset.card_le_card hsub_filt
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard_le
    omega
  let midSet := (Finset.Icc lowCount i).image (elemAt F)
  have hmid_sub : midSet ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_Icc] at hu
    exact elemAt_mem (by omega)
  have hmid_inj : Set.InjOn (elemAt F) (Finset.Icc lowCount i : Set ℕ) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    rcases lt_trichotomy a b with hlt | h | hgt
    · exact absurd heq (ne_of_lt (elemAt_strictMono hlt (by omega)))
    · exact h
    · exact absurd heq (ne_of_gt (elemAt_strictMono hgt (by omega)))
  have hmid_card : midSet.card = i + 1 - lowCount := by
    rw [Finset.card_image_of_injOn hmid_inj, Nat.card_Icc]
  have hmid_gt : ∀ x ∈ midSet, cutoff < x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_Icc] at hu
    exact hgt_cutoff u hu.1 (by omega)
  have hshift := isPositiveSidonFinset_shift (isPositiveSidonFinset_subset hF hmid_sub)
    cutoff hmid_gt
  let shiftedSet := midSet.image (fun x => x - cutoff)
  have hsh_card : shiftedSet.card = i + 1 - lowCount := by
    dsimp [shiftedSet]
    rw [hshift.2, hmid_card]
  have hsh_le := lindstromLower_le_last hshift.1 (by omega)
  have hlast_mem : elemAt shiftedSet (shiftedSet.card - 1) ∈ shiftedSet :=
    elemAt_mem (by omega)
  rcases Finset.mem_image.mp hlast_mem with ⟨x, hx, heq_sh⟩
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
  rw [Finset.mem_Icc] at hu
  have hu_le : elemAt F u ≤ elemAt F i := elemAt_mono hu.2 hi
  have hu_gt : cutoff < elemAt F u := hgt_cutoff u hu.1 (by omega)
  rw [hsh_card] at hsh_le heq_sh
  dsimp only [shiftedSet, lowCount] at *
  omega

/-- Rewriting `finsetReciprocalSum F` as the indexed sum of `1 / elemAt F i` over `range F.card`. -/
theorem finsetReciprocalSum_eq_sum_elemAt (F : Finset ℕ) :
    finsetReciprocalSum F = ∑ i ∈ Finset.range F.card, (1 : ℝ) / (elemAt F i : ℝ) := by
  unfold finsetReciprocalSum
  have hinj : Set.InjOn (elemAt F) (Finset.range F.card : Set ℕ) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    rcases lt_trichotomy a b with hlt | h | hgt
    · exact absurd heq (ne_of_lt (elemAt_strictMono hlt hb))
    · exact h
    · exact absurd heq (ne_of_gt (elemAt_strictMono hgt ha))
  have himg : (Finset.range F.card).image (elemAt F) = F := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      exact elemAt_mem hi
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  conv_lhs => rw [← himg]
  rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]

/-- Pointwise reciprocal bound at index `i` from the Master Discrete Lindström Inequality with odd
order parameter `r = 2 * halfOrder - 1`. -/
theorem odd_order_reciprocal_step_le {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {halfOrder i : ℕ} (hhalf : 1 ≤ halfOrder) (hlo : 2 * halfOrder ≤ i) (hi : i < F.card) :
    (1 : ℝ) / (elemAt F i : ℝ) ≤
      ((2 * halfOrder : ℕ) : ℝ) / ((2 * halfOrder - 1 : ℕ) : ℝ) *
        ((1 : ℝ) / ((i - halfOrder : ℕ) : ℝ) - (1 : ℝ) / ((i + 1 - halfOrder : ℕ) : ℝ)) := by
  let r := 2 * halfOrder - 1
  let n := i + 1
  let m := i - halfOrder
  have hr_pos : 1 ≤ r := by omega
  have hr_lt : r < n := by omega
  have hm_pos : 1 ≤ m := by omega
  have hm_succ : i + 1 - halfOrder = m + 1 := by omega
  have hr_succ : r + 1 = 2 * halfOrder := by omega
  let prefixSet := (Finset.range n).image (elemAt F)
  have hsub : prefixSet ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_range] at hu
    exact elemAt_mem (by omega)
  have hinj : Set.InjOn (elemAt F) (Finset.range n : Set ℕ) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    rcases lt_trichotomy a b with hlt | h | hgt
    · exact absurd heq (ne_of_lt (elemAt_strictMono hlt (by omega)))
    · exact h
    · exact absurd heq (ne_of_gt (elemAt_strictMono hgt (by omega)))
  have hcard : prefixSet.card = n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsidon_pre : IsPositiveSidonFinset prefixSet := isPositiveSidonFinset_subset hF hsub
  have hmaster := master_lindstrom_span_bound hsidon_pre (r := r) hr_pos (by omega)
  rw [hcard] at hmaster
  have hhalf_div : r * (r + 1) / 2 = r * halfOrder := by
    rw [hr_succ]
    have hmul : r * (2 * halfOrder) = (r * halfOrder) * 2 := by ring
    rw [hmul, Nat.mul_div_cancel _ (by omega : 0 < 2)]
  have ht_eq : r * n - r * (r + 1) / 2 = r * (m + 1) := by
    rw [hhalf_div, ← Nat.mul_sub_left_distrib, hm_succ]
  have hlast_le : elemAt prefixSet (n - 1) ≤ elemAt F i := by
    have hmem : elemAt prefixSet (prefixSet.card - 1) ∈ prefixSet := elemAt_mem (by omega)
    rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
    rw [Finset.mem_range] at hu
    rw [hcard] at heq
    rw [← heq]
    exact elemAt_mono (by omega) hi
  have hspan_le : elemAt prefixSet (n - 1) - elemAt prefixSet 0 ≤ elemAt F i :=
    le_trans (Nat.sub_le _ _) hlast_le
  have hprod_nat : r * (m * (m + 1)) ≤ (r + 1) * elemAt F i := by
    let t := r * n - r * (r + 1) / 2
    have ht_val : t = r * (m + 1) := ht_eq
    have hlhs : 6 * r * (r * (m * (m + 1))) ≤
        6 * t * (t + 1) + (r - 1) * r * (r + 1) * (r + 2) := by
      have hsq : 6 * r * (r * (m * (m + 1))) ≤ 6 * t * t := by
        rw [ht_val]
        calc
          6 * r * (r * (m * (m + 1))) ≤ 6 * r * (r * ((m + 1) * (m + 1))) :=
            Nat.mul_le_mul_left (6 * r) (Nat.mul_le_mul_left r (Nat.mul_le_mul_right (m + 1) (by omega)))
          _ = 6 * (r * (m + 1)) * (r * (m + 1)) := by ring
      have htt : 6 * t * t ≤ 6 * t * (t + 1) :=
        Nat.mul_le_mul_left (6 * t) (Nat.le_succ t)
      exact le_trans hsq (le_trans htt (Nat.le_add_right _ _))
    have hrhs : 6 * r * (r + 1) * (elemAt prefixSet (n - 1) - elemAt prefixSet 0) ≤
        6 * r * ((r + 1) * elemAt F i) := by
      calc
        6 * r * (r + 1) * (elemAt prefixSet (n - 1) - elemAt prefixSet 0) ≤
            6 * r * (r + 1) * elemAt F i := Nat.mul_le_mul_left _ hspan_le
        _ = 6 * r * ((r + 1) * elemAt F i) := by ring
    have hcomb : 6 * r * (r * (m * (m + 1))) ≤ 6 * r * ((r + 1) * elemAt F i) :=
      le_trans hlhs (le_trans hmaster hrhs)
    exact Nat.le_of_mul_le_mul_left hcomb (by omega : 0 < 6 * r)
  have hr_def : 2 * halfOrder - 1 = r := rfl
  have hm_def : i - halfOrder = m := rfl
  rw [hm_def, hm_succ, hr_def, ← hr_succ]
  have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmsucc_real : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hs_pos : 1 ≤ elemAt F i := elemAt_pos hF hi
  have hs_real : (0 : ℝ) < (elemAt F i : ℝ) := by exact_mod_cast hs_pos
  have hdiff_eq :
      (1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) =
        (1 : ℝ) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_real
    have hmsucc_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hmsucc_real
    push_cast
    field_simp
    ring
  rw [hdiff_eq]
  have hprod_real :
      (r : ℝ) * ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) * (elemAt F i : ℝ) := by
    exact_mod_cast hprod_nat
  have hdenom_pos : (0 : ℝ) < (r : ℝ) * ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) :=
    mul_pos hr_real (mul_pos hm_real hmsucc_real)
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hs_real hdenom_pos, one_mul]
  linarith

/-- Telescoping upper bound on `∑_{i ∈ Ico a b} 1 / elemAt F i` using odd Lindström order
`r = 2 * halfOrder - 1`. -/
theorem odd_order_reciprocal_sum_Ico_le {F : Finset ℕ} (hF : IsPositiveSidonFinset F)
    {halfOrder a : ℕ} (hhalf : 1 ≤ halfOrder) (ha : 2 * halfOrder ≤ a) :
    ∀ (d : ℕ), a + d ≤ F.card →
      ∑ i ∈ Finset.Ico a (a + d), (1 : ℝ) / (elemAt F i : ℝ) ≤
        ((2 * halfOrder : ℕ) : ℝ) / ((2 * halfOrder - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((a - halfOrder : ℕ) : ℝ) - (1 : ℝ) / ((a + d - halfOrder : ℕ) : ℝ))
  | 0, _ => by simp
  | d + 1, hhi => by
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
    have ih := odd_order_reciprocal_sum_Ico_le hF hhalf ha d (by omega)
    have hstep := odd_order_reciprocal_step_le hF hhalf (i := a + d) (by omega) (by omega)
    have hidx : a + d + 1 - halfOrder = a + (d + 1) - halfOrder := by omega
    rw [hidx] at hstep ⊢
    have htele_add :
        ((2 * halfOrder : ℕ) : ℝ) / ((2 * halfOrder - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((a - halfOrder : ℕ) : ℝ) - (1 : ℝ) / ((a + d - halfOrder : ℕ) : ℝ)) +
        ((2 * halfOrder : ℕ) : ℝ) / ((2 * halfOrder - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((a + d - halfOrder : ℕ) : ℝ) -
            (1 : ℝ) / ((a + (d + 1) - halfOrder : ℕ) : ℝ)) =
        ((2 * halfOrder : ℕ) : ℝ) / ((2 * halfOrder - 1 : ℕ) : ℝ) *
          ((1 : ℝ) / ((a - halfOrder : ℕ) : ℝ) -
            (1 : ℝ) / ((a + (d + 1) - halfOrder : ℕ) : ℝ)) := by ring
    linarith

end TruthMines.Results.SidonDistinctDistanceConstant
