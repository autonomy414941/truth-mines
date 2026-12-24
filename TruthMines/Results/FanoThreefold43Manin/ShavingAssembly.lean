module

public import TruthMines.Results.FanoThreefold43Manin.LatticeShaving

open scoped Classical

@[expose] public noncomputable section

namespace TruthMines.Results.FanoThreefold43Manin

/-!
# Section 3c–4: Quadratic-`x` Lattice Cancellation, Dyadic Shell Sum & Möbius Shaving

Completes `card_s5Triples_dyadic_le`, the three intermediate lattice shavings
(`SmallX`, `NearDiag`, `SmallF1`) via the 2-regime `(Z₀, A₀)` sum `card_folded_shell_XYE_le`,
and the truncated Möbius inversion theorem `abs_openTriples_sub_two_mobius_main_le`.
-/

lemma s5Triples_eq_empty_of_gt {X₀ Z₀ E₀ A₀ : ℕ}
    (hgt : 16 * X₀ ^ 2 * Z₀ < E₀ * A₀) :
    s5Triples X₀ Z₀ E₀ A₀ = ∅ := by
  by_contra hne
  obtain ⟨⟨x, z, e⟩, ht⟩ := Finset.nonempty_of_ne_empty hne
  obtain ⟨hprod, he_dvd, ha_lo, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨hx_f, hprod2⟩ := Finset.mem_product.mp hprod
  obtain ⟨hz_f, he_ico⟩ := Finset.mem_product.mp hprod2
  obtain ⟨_, _, _, hx_hi⟩ := Finset.mem_filter.mp hx_f
  obtain ⟨_, _, _, _, hz_hi⟩ := Finset.mem_filter.mp hz_f
  have he_lo : E₀ ≤ e := (Finset.mem_Ico.mp he_ico).1
  dsimp only at he_dvd ha_lo
  have hx1 : x.1.natAbs ≤ 2 * X₀ := (le_max_left _ _).trans hx_hi.le
  have hx2 : x.2.natAbs ≤ 2 * X₀ := (le_max_right _ _).trans hx_hi.le
  have hz1 : z.1.natAbs ≤ 2 * Z₀ := (le_max_left _ _).trans hz_hi.le
  have hz2 : z.2.natAbs ≤ 2 * Z₀ := (le_max_right _ _).trans hz_hi.le
  have hS_le : (sQuad z x).natAbs ≤ 16 * X₀ ^ 2 * Z₀ := by
    unfold sQuad
    calc (z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2).natAbs
        ≤ (z.2 * x.1 ^ 2).natAbs + (z.1 * x.2 ^ 2).natAbs := Int.natAbs_sub_le _ _
      _ = z.2.natAbs * x.1.natAbs ^ 2 + z.1.natAbs * x.2.natAbs ^ 2 := by
          simp [Int.natAbs_mul, Int.natAbs_pow]
      _ ≤ (2 * Z₀) * (2 * X₀) ^ 2 + (2 * Z₀) * (2 * X₀) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul hz2 (Nat.pow_le_pow_left hx1 2))
            (Nat.mul_le_mul hz1 (Nat.pow_le_pow_left hx2 2))
      _ = 16 * X₀ ^ 2 * Z₀ := by ring
  have hEA_le : E₀ * A₀ ≤ (sQuad z x).natAbs := by
    calc E₀ * A₀ ≤ e * ((sQuad z x).natAbs / e) := Nat.mul_le_mul he_lo ha_lo
      _ = (sQuad z x).natAbs := Nat.mul_div_cancel' he_dvd
  omega

def zHalfSet (Z₀ : ℕ) : Finset (ℤ × ℤ) :=
  (intBox2 (2 * Z₀)).filter fun z =>
    Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ ¬ IsSquare (z.1 * z.2) ∧
      z.1.natAbs ≤ z.2.natAbs ∧ Z₀ ≤ z.2.natAbs ∧ z.2.natAbs < 2 * Z₀

lemma card_s5Triples_le_four_half (X₀ Z₀ E₀ A₀ : ℕ) :
    ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) ≤
      4 * ∑ z ∈ zHalfSet Z₀,
        ∑ d ∈ Finset.Ico (min E₀ A₀) (2 * min E₀ A₀),
          (((intBox2 (2 * X₀)).filter fun x =>
              Int.gcd x.1 x.2 = 1 ∧ (d : ℤ) ∣ sQuad z x ∧
                (sQuad z x).natAbs ≤ 4 * E₀ * A₀).card : ℝ) := by
  let D₀ := min E₀ A₀
  let X_fib (z : ℤ × ℤ) (d : ℕ) : Finset (ℤ × ℤ) :=
    (intBox2 (2 * X₀)).filter fun x =>
      Int.gcd x.1 x.2 = 1 ∧ (d : ℤ) ∣ sQuad z x ∧ (sQuad z x).natAbs ≤ 4 * E₀ * A₀
  let Half : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
    (zHalfSet Z₀).biUnion fun z =>
      (Finset.Ico D₀ (2 * D₀)).biUnion fun d =>
        (X_fib z d).image fun x => (x, z, d)
  let swap3 (u : (ℤ × ℤ) × (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × (ℤ × ℤ) × ℕ :=
    ((u.1.2, u.1.1), (u.2.1.2, u.2.1.1), u.2.2)
  have hsub_min : s5MinTriples X₀ Z₀ E₀ A₀ ⊆ Half.biUnion (fun u => {u, swap3 u}) := by
    intro ⟨x, z, d⟩ ht
    obtain ⟨hprod, hd_dvd, hS_le⟩ := Finset.mem_filter.mp ht
    obtain ⟨hx_f, hprod2⟩ := Finset.mem_product.mp hprod
    obtain ⟨hz_f, hd_ico⟩ := Finset.mem_product.mp hprod2
    obtain ⟨hx_box, hx_cop, _, _⟩ := Finset.mem_filter.mp hx_f
    obtain ⟨hz_box, hz_cop, hz1, hz2, hnsq, hz_lo, hz_hi⟩ := Finset.mem_filter.mp hz_f
    dsimp only at hd_dvd hS_le
    rcases le_or_gt z.1.natAbs z.2.natAbs with hz_le | hz_gt
    · have hmax_z : MaxNorm2 z = z.2.natAbs := max_eq_right hz_le
      have hz_half : z ∈ zHalfSet Z₀ := Finset.mem_filter.mpr
        ⟨hz_box, hz_cop, hz1, hz2, hnsq, hz_le, hmax_z ▸ hz_lo, hmax_z ▸ hz_hi⟩
      have hx_mem : x ∈ X_fib z d := Finset.mem_filter.mpr ⟨hx_box, hx_cop, hd_dvd, hS_le⟩
      have hu_mem : (x, z, d) ∈ Half := Finset.mem_biUnion.mpr ⟨z, hz_half,
        Finset.mem_biUnion.mpr ⟨d, hd_ico, Finset.mem_image.mpr ⟨x, hx_mem, rfl⟩⟩⟩
      exact Finset.mem_biUnion.mpr ⟨(x, z, d), hu_mem, by simp⟩
    · let x' : ℤ × ℤ := (x.2, x.1)
      let z' : ℤ × ℤ := (z.2, z.1)
      have hz'_le : z'.1.natAbs ≤ z'.2.natAbs := hz_gt.le
      have hmax_z : MaxNorm2 z = z.1.natAbs := max_eq_left hz_gt.le
      have hz'_box : z' ∈ intBox2 (2 * Z₀) := by
        rw [mem_intBox2_iff] at hz_box ⊢
        unfold MaxNorm2 at hz_box ⊢; dsimp [z']; rw [max_comm]; exact hz_box
      have hx'_box : x' ∈ intBox2 (2 * X₀) := by
        rw [mem_intBox2_iff] at hx_box ⊢
        unfold MaxNorm2 at hx_box ⊢; dsimp [x']; rw [max_comm]; exact hx_box
      have hz'_cop : Int.gcd z'.1 z'.2 = 1 := by dsimp [z']; rw [Int.gcd_comm]; exact hz_cop
      have hx'_cop : Int.gcd x'.1 x'.2 = 1 := by dsimp [x']; rw [Int.gcd_comm]; exact hx_cop
      have hnsq' : ¬ IsSquare (z'.1 * z'.2) := by dsimp [z']; rw [mul_comm]; exact hnsq
      have hsQuad_neg : sQuad z' x' = -sQuad z x := by unfold sQuad; dsimp [z', x']; ring
      have hd_dvd' : (d : ℤ) ∣ sQuad z' x' := by rw [hsQuad_neg]; exact dvd_neg.mpr hd_dvd
      have hS_le' : (sQuad z' x').natAbs ≤ 4 * E₀ * A₀ := by
        rw [hsQuad_neg, Int.natAbs_neg]; exact hS_le
      have hz'_half : z' ∈ zHalfSet Z₀ := Finset.mem_filter.mpr
        ⟨hz'_box, hz'_cop, hz2, hz1, hnsq', hz'_le, hmax_z ▸ hz_lo, hmax_z ▸ hz_hi⟩
      have hx'_mem : x' ∈ X_fib z' d := Finset.mem_filter.mpr ⟨hx'_box, hx'_cop, hd_dvd', hS_le'⟩
      have hu'_mem : (x', z', d) ∈ Half := Finset.mem_biUnion.mpr ⟨z', hz'_half,
        Finset.mem_biUnion.mpr ⟨d, hd_ico, Finset.mem_image.mpr ⟨x', hx'_mem, rfl⟩⟩⟩
      exact Finset.mem_biUnion.mpr ⟨(x', z', d), hu'_mem, by dsimp [swap3, x', z']; simp⟩
  have hmin_le : (s5MinTriples X₀ Z₀ E₀ A₀).card ≤ 2 * Half.card := by
    calc (s5MinTriples X₀ Z₀ E₀ A₀).card
        ≤ (Half.biUnion (fun u => {u, swap3 u})).card := Finset.card_le_card hsub_min
      _ ≤ ∑ u ∈ Half, ({u, swap3 u} : Finset _).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Half, 2 := Finset.sum_le_sum fun u _ =>
          (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * Half.card := by simp [mul_comm]
  have hhalf_le : Half.card ≤ ∑ z ∈ zHalfSet Z₀, ∑ d ∈ Finset.Ico D₀ (2 * D₀), (X_fib z d).card := by
    calc Half.card
        ≤ ∑ z ∈ zHalfSet Z₀,
            ((Finset.Ico D₀ (2 * D₀)).biUnion fun d => (X_fib z d).image fun x => (x, z, d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ z ∈ zHalfSet Z₀, ∑ d ∈ Finset.Ico D₀ (2 * D₀),
            ((X_fib z d).image fun x => (x, z, d)).card :=
          Finset.sum_le_sum fun z _ => Finset.card_biUnion_le
      _ ≤ ∑ z ∈ zHalfSet Z₀, ∑ d ∈ Finset.Ico D₀ (2 * D₀), (X_fib z d).card :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun d _ => Finset.card_image_le
  have hnat : (s5Triples X₀ Z₀ E₀ A₀).card ≤
      4 * ∑ z ∈ zHalfSet Z₀, ∑ d ∈ Finset.Ico D₀ (2 * D₀), (X_fib z d).card := by
    calc (s5Triples X₀ Z₀ E₀ A₀).card
        ≤ 2 * (s5MinTriples X₀ Z₀ E₀ A₀).card := card_s5Triples_le_two_s5MinTriples X₀ Z₀ E₀ A₀
      _ ≤ 2 * (2 * Half.card) := Nat.mul_le_mul_left 2 hmin_le
      _ = 4 * Half.card := by ring
      _ ≤ 4 * ∑ z ∈ zHalfSet Z₀, ∑ d ∈ Finset.Ico D₀ (2 * D₀), (X_fib z d).card :=
          Nat.mul_le_mul_left 4 hhalf_le
  exact_mod_cast hnat

private def wHar (G₁ G₂ u : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc ((G₁ + u - 1) / u) (G₂ / u), (1 : ℝ) / (q : ℝ)

private lemma wHar_nonneg_and_le_two {G₁ G₂ u : ℕ}
    (hG₁ : 1 ≤ G₁) (hG₂ : G₂ ≤ 2 * G₁) (hu : 1 ≤ u) :
    0 ≤ wHar G₁ G₂ u ∧ wHar G₁ G₂ u ≤ 2 := by
  refine ⟨Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  set q₁ := (G₁ + u - 1) / u
  set q₂ := G₂ / u
  have hq₁_pos : 1 ≤ q₁ := Nat.div_pos (by omega) hu
  have hq₁_r : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
  have hq₁_mul : G₁ ≤ q₁ * u := by
    have hlt : G₁ + u - 1 < q₁ * u + u := Nat.lt_div_mul_add hu
    omega
  have hq₂_le : q₂ ≤ 2 * q₁ := by
    have h1 : q₂ * u ≤ G₂ := Nat.div_mul_le_self G₂ u
    have h2 : q₂ * u ≤ (2 * q₁) * u := by
      calc q₂ * u ≤ G₂ := h1
        _ ≤ 2 * G₁ := hG₂
        _ ≤ 2 * (q₁ * u) := Nat.mul_le_mul_left 2 hq₁_mul
        _ = (2 * q₁) * u := by ring
    exact Nat.le_of_mul_le_mul_right h2 hu
  have hcard : ((Finset.Icc q₁ q₂).card : ℝ) ≤ 2 * (q₁ : ℝ) := by
    have hc : (Finset.Icc q₁ q₂).card ≤ 2 * q₁ := by
      rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  unfold wHar
  change (∑ q ∈ Finset.Icc q₁ q₂, (1 : ℝ) / (q : ℝ)) ≤ 2
  calc (∑ q ∈ Finset.Icc q₁ q₂, (1 : ℝ) / (q : ℝ))
      ≤ ∑ _q ∈ Finset.Icc q₁ q₂, ((1 : ℝ) / (q₁ : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq_ge : (q₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
        exact one_div_le_one_div_of_le hq₁_r hq_ge
    _ = ((Finset.Icc q₁ q₂).card : ℝ) * ((1 : ℝ) / (q₁ : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (q₁ : ℝ)) * ((1 : ℝ) / (q₁ : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg zero_le_one hq₁_r.le)
    _ = 2 := by field_simp [hq₁_r.ne']

private lemma sum_wGood_Icc_split (D : ℤ) {G₁ G₂ : ℕ} (hG₁ : 1 ≤ G₁) (U_cut : ℕ) :
    (∑ m ∈ Finset.Icc G₁ G₂, wGood D m) =
      (∑ u ∈ Finset.Icc (1 : ℕ) (min U_cut G₂),
        (chiZ D u : ℝ) * (wHar G₁ G₂ u / (u : ℝ))) +
      (∑ q ∈ Finset.Icc (1 : ℕ) G₂,
        ((1 : ℝ) / (q : ℝ)) *
          (∑ u ∈ Finset.Icc (max (U_cut + 1) ((G₁ + q - 1) / q)) (G₂ / q),
            (chiZ D u : ℝ) / (u : ℝ))) := by
  let Pairs : Finset (ℕ × ℕ) :=
    (Finset.Icc (1 : ℕ) G₂ ×ˢ Finset.Icc (1 : ℕ) G₂).filter
      (fun p => G₁ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ G₂)
  let term (p : ℕ × ℕ) : ℝ := (chiZ D p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)
  have hlhs : (∑ m ∈ Finset.Icc G₁ G₂, wGood D m) = ∑ p ∈ Pairs, term p := by
    have hmaps : ∀ p ∈ Pairs, p.1 * p.2 ∈ Finset.Icc G₁ G₂ := fun p hp =>
      Finset.mem_Icc.mpr (Finset.mem_filter.mp hp).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hm_pos : 1 ≤ m := hG₁.trans hm1
    unfold wGood
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun u _ => (u, m / u)) ?_ ?_ ?_ ?_
    · intro u hu
      have hu_dvd : u ∣ m := (Nat.mem_divisors.mp hu).1
      have hu_pos : 1 ≤ u := Nat.pos_of_dvd_of_pos hu_dvd hm_pos
      have hu_le : u ≤ G₂ := (Nat.le_of_dvd hm_pos hu_dvd).trans hm2
      have hq_pos : 1 ≤ m / u := Nat.div_pos (Nat.le_of_dvd hm_pos hu_dvd) hu_pos
      have hq_le : m / u ≤ G₂ := (Nat.div_le_self m u).trans hm2
      have hmul : u * (m / u) = m := Nat.mul_div_cancel' hu_dvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩,
          Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩⟩,
          hmul.symm ▸ hm1, hmul.symm ▸ hm2⟩, hmul⟩
    · intro u₁ _ u₂ _ heq; exact (Prod.mk.inj heq).1
    · intro ⟨u, q⟩ hp
      obtain ⟨_, hmul⟩ := Finset.mem_filter.mp hp
      dsimp only at hmul
      have hu_dvd : u ∣ m := ⟨q, hmul.symm⟩
      have hu_pos : 1 ≤ u := Nat.pos_of_dvd_of_pos hu_dvd hm_pos
      refine ⟨u, Nat.mem_divisors.mpr ⟨hu_dvd, by omega⟩, ?_⟩
      ext
      · rfl
      · dsimp; rw [← hmul, Nat.mul_div_right q hu_pos]
    · intro u hu
      dsimp [term]
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1]
  rw [hlhs]
  let Pairs_lo := Pairs.filter (fun p => p.1 ≤ U_cut)
  let Pairs_hi := Pairs.filter (fun p => ¬ p.1 ≤ U_cut)
  have hunion : Pairs = Pairs_lo ∪ Pairs_hi := by
    ext p; simp only [Pairs_lo, Pairs_hi, Finset.mem_union, Finset.mem_filter]
    by_cases h : p.1 ≤ U_cut <;> tauto
  have hdisj : Disjoint Pairs_lo Pairs_hi := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · have hmaps_lo : ∀ p ∈ Pairs_lo, p.1 ∈ Finset.Icc (1 : ℕ) (min U_cut G₂) := by
      intro p hp
      obtain ⟨hpP, hleU⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hpP
      obtain ⟨hu_icc, _⟩ := Finset.mem_product.mp hprod
      obtain ⟨hu1, huG⟩ := Finset.mem_Icc.mp hu_icc
      exact Finset.mem_Icc.mpr ⟨hu1, le_min hleU huG⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_lo]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hu1, hu_min⟩ := Finset.mem_Icc.mp hu
    have huU : u ≤ U_cut := (le_min_iff.mp hu_min).1
    have huG : u ≤ G₂ := (le_min_iff.mp hu_min).2
    symm
    unfold wHar
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_bij (fun q _ => (u, q)) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
      have hmul_lo : G₁ ≤ u * q := by
        have hlt : G₁ + u - 1 < ((G₁ + u - 1) / u) * u + u := Nat.lt_div_mul_add hu1
        have h1 : G₁ ≤ ((G₁ + u - 1) / u) * u := by omega
        calc G₁ ≤ ((G₁ + u - 1) / u) * u := h1
          _ ≤ q * u := Nat.mul_le_mul_right u hq1
          _ = u * q := mul_comm q u
      have hmul_hi : u * q ≤ G₂ := by
        calc u * q = q * u := mul_comm u q
          _ ≤ (G₂ / u) * u := Nat.mul_le_mul_right u hq2
          _ ≤ G₂ := Nat.div_mul_le_self G₂ u
      have hq_pos : 1 ≤ q := by
        by_contra h0; have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hmul_lo; omega
      have hqG : q ≤ G₂ := (Nat.le_mul_of_pos_left q hu1).trans hmul_hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huG⟩,
          Finset.mem_Icc.mpr ⟨hq_pos, hqG⟩⟩, hmul_lo, hmul_hi⟩, huU⟩, rfl⟩
    · intro q₁ _ q₂ _ heq; exact (Prod.mk.inj heq).2
    · intro ⟨u', q⟩ hp
      obtain ⟨hpL, hu_eq⟩ := Finset.mem_filter.mp hp
      dsimp only at hu_eq; subst u'
      obtain ⟨hpP, _⟩ := Finset.mem_filter.mp hpL
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hpP
      dsimp only at hlo hhi
      refine ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · rw [Nat.div_le_iff_le_mul_add_pred hu1]
        have : u * q = q * u := mul_comm u q
        omega
      · exact (Nat.le_div_iff_mul_le hu1).mpr (by rw [mul_comm]; exact hhi)
    · intro q _
      dsimp [term]; rw [Nat.cast_mul]; ring
  · have hmaps_hi : ∀ p ∈ Pairs_hi, p.2 ∈ Finset.Icc (1 : ℕ) G₂ := by
      intro p hp
      obtain ⟨hpP, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hpP
      exact (Finset.mem_product.mp hprod).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_hi]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq1, hqG⟩ := Finset.mem_Icc.mp hq
    symm
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => (u, q)) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Icc.mp hu
      have hu_gtU : U_cut + 1 ≤ u := (max_le_iff.mp hu_lo).1
      have hu_div : (G₁ + q - 1) / q ≤ u := (max_le_iff.mp hu_lo).2
      have hmul_lo : G₁ ≤ u * q := by
        have hlt : G₁ + q - 1 < ((G₁ + q - 1) / q) * q + q := Nat.lt_div_mul_add hq1
        have huq : ((G₁ + q - 1) / q) * q ≤ u * q := Nat.mul_le_mul_right q hu_div
        omega
      have hmul_hi : u * q ≤ G₂ :=
        (Nat.mul_le_mul_right q hu_hi).trans (Nat.div_mul_le_self G₂ q)
      have hu1 : 1 ≤ u := by omega
      have huG : u ≤ G₂ := (Nat.le_mul_of_pos_right u hq1).trans hmul_hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huG⟩,
          Finset.mem_Icc.mpr ⟨hq1, hqG⟩⟩, hmul_lo, hmul_hi⟩, by omega⟩, rfl⟩
    · intro u₁ _ u₂ _ heq; exact (Prod.mk.inj heq).1
    · intro ⟨u, q'⟩ hp
      obtain ⟨hpH, hq_eq⟩ := Finset.mem_filter.mp hp
      dsimp only at hq_eq; subst q'
      obtain ⟨hpP, hnleU⟩ := Finset.mem_filter.mp hpH
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hpP
      dsimp only at hlo hhi hnleU
      refine ⟨u, Finset.mem_Icc.mpr ⟨max_le_iff.mpr ⟨by omega, ?_⟩, ?_⟩, rfl⟩
      · rw [Nat.div_le_iff_le_mul_add_pred hq1]
        have : u * q = q * u := mul_comm u q
        omega
      · exact (Nat.le_div_iff_mul_le hq1).mpr hhi
    · intro u _
      dsimp [term]; rw [Nat.cast_mul]; ring

private lemma pieceB_pointwise_le_one {B : ℝ} (hB_large : Real.exp 32 ≤ B)
    {Z₁ Z₀ G₁ G₂ : ℕ} (hZ₁ : 1 ≤ Z₁) (hZ₀ : 1 ≤ Z₀)
    (hZ₀_B : (Z₀ : ℝ) ≤ 2 * B) (hG₂_B : (G₂ : ℝ) ≤ B ^ 4)
    {z : ℤ × ℤ} (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) (hnsq : ¬ IsSquare (z.1 * z.2))
    (hz_le : z.1.natAbs ≤ z.2.natAbs)
    (hz1_hi : z.1.natAbs < 2 * Z₁) (hz2_hi : z.2.natAbs < 2 * Z₀) :
    let L := Real.log B
    let U_cut := Nat.floor (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10) + 1
    |(∑ q ∈ Finset.Icc (1 : ℕ) G₂,
        ((1 : ℝ) / (q : ℝ)) *
          (∑ u ∈ Finset.Icc (max (U_cut + 1) ((G₁ + q - 1) / q)) (G₂ / q),
            (chiZ (z.1 * z.2) u : ℝ) / (u : ℝ)))| ≤ 1 := by
  intro L U_cut
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have hL_pos : 0 < L := by linarith
  have hB_ge_64 : (64 : ℝ) ≤ B := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
    have hexp : (Real.exp 1) ^ 32 = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (64 : ℝ) ≤ (2 : ℝ) ^ 32 by norm_num]
  rcases eq_zero_or_pos G₂ with rfl | hG₂_pos
  · simp
  · set N_z := (z.1 * z.2).natAbs
    have hD_ne : z.1 * z.2 ≠ 0 := mul_ne_zero hz1 hz2
    have hNz_pos : 1 ≤ N_z := Int.natAbs_pos.mpr hD_ne
    have hNz_lt : N_z ≤ 4 * (Z₁ * Z₀) := by
      calc N_z = z.1.natAbs * z.2.natAbs := Int.natAbs_mul z.1 z.2
        _ ≤ (2 * Z₁) * (2 * Z₀) := Nat.mul_le_mul hz1_hi.le hz2_hi.le
        _ = 4 * (Z₁ * Z₀) := by ring
    have hsqrt_Nz : Real.sqrt (N_z : ℝ) ≤ 2 * Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) := by
      have h1 : (N_z : ℝ) ≤ (2 : ℝ) ^ 2 * ((Z₁ * Z₀ : ℕ) : ℝ) := by
        have : (N_z : ℝ) ≤ ((4 * (Z₁ * Z₀) : ℕ) : ℝ) := by exact_mod_cast hNz_lt
        push_cast at this ⊢; linarith
      calc Real.sqrt (N_z : ℝ)
          ≤ Real.sqrt ((2 : ℝ) ^ 2 * ((Z₁ * Z₀ : ℕ) : ℝ)) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hlog_Nz : 1 + Real.log (4 * (N_z : ℝ)) ≤ 4 * L := by
      have hNz_Z₀ : N_z ≤ 4 * Z₀ ^ 2 := by
        calc N_z = z.1.natAbs * z.2.natAbs := Int.natAbs_mul z.1 z.2
          _ ≤ (2 * Z₀) * (2 * Z₀) := Nat.mul_le_mul (hz_le.trans hz2_hi.le) hz2_hi.le
          _ = 4 * Z₀ ^ 2 := by ring
      have h4Nz_B3 : 4 * (N_z : ℝ) ≤ B ^ 3 := by
        have h1 : (N_z : ℝ) ≤ 4 * (Z₀ : ℝ) ^ 2 := by
          have : (N_z : ℝ) ≤ ((4 * Z₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hNz_Z₀
          push_cast at this; exact this
        calc 4 * (N_z : ℝ) ≤ 16 * (Z₀ : ℝ) ^ 2 := by linarith
          _ ≤ 16 * (2 * B) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg Z₀) hZ₀_B 2) (by norm_num)
          _ = 64 * B ^ 2 := by ring
          _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right hB_ge_64 (sq_nonneg B)
          _ = B ^ 3 := by ring
      have hlog3 : Real.log (4 * (N_z : ℝ)) ≤ 3 * L := by
        have hpos4 : (0 : ℝ) < 4 * (N_z : ℝ) := by
          have : (1 : ℝ) ≤ (N_z : ℝ) := by exact_mod_cast hNz_pos
          linarith
        calc Real.log (4 * (N_z : ℝ))
            ≤ Real.log (B ^ 3) := Real.log_le_log hpos4 h4Nz_B3
          _ = 3 * L := by dsimp [L]; rw [Real.log_pow]; norm_num
      linarith
    have hsZZ_pos : 0 < Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hZ₁ hZ₀)
    have hU_ge : Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10 ≤ (U_cut + 1 : ℕ) := by
      have h1 : Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10 <
          (Nat.floor (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ((U_cut + 1 : ℕ) : ℝ) =
          (Nat.floor (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10) : ℝ) + 2 := by
        dsimp [U_cut]; push_cast; ring
      linarith
    have hq_bound : ∀ q ∈ Finset.Icc (1 : ℕ) G₂,
        |((1 : ℝ) / (q : ℝ)) *
          (∑ u ∈ Finset.Icc (max (U_cut + 1) ((G₁ + q - 1) / q)) (G₂ / q),
            (chiZ (z.1 * z.2) u : ℝ) / (u : ℝ))| ≤
        ((1 : ℝ) / (q : ℝ)) * (128 / L ^ 9) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      set K₁ := max (U_cut + 1) ((G₁ + q - 1) / q)
      have hK₁_ge : U_cut + 1 ≤ K₁ := le_max_left _ _
      have hK₁_pos : 1 ≤ K₁ := by omega
      have hK₁_r : Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10 ≤ (K₁ : ℝ) :=
        hU_ge.trans (by exact_mod_cast hK₁_ge)
      have hpv := abs_sum_chiZ_div_Icc_polya_le hD_ne hnsq hK₁_pos (G₂ / q)
      have hinner :
          |(∑ u ∈ Finset.Icc K₁ (G₂ / q), (chiZ (z.1 * z.2) u : ℝ) / (u : ℝ))| ≤
            128 / L ^ 9 := by
        calc |(∑ u ∈ Finset.Icc K₁ (G₂ / q), (chiZ (z.1 * z.2) u : ℝ) / (u : ℝ))|
            ≤ 16 * Real.sqrt (N_z : ℝ) * (1 + Real.log (4 * (N_z : ℝ))) / (K₁ : ℝ) := hpv
          _ ≤ 16 * (2 * Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) * (4 * L) /
                (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10) := by
              refine div_le_div₀ (by positivity) ?_ (mul_pos hsZZ_pos (pow_pos hL_pos 10)) hK₁_r
              have hnn_log : 0 ≤ 1 + Real.log (4 * (N_z : ℝ)) := by
                have : (1 : ℝ) ≤ 4 * (N_z : ℝ) := by
                  have : (1 : ℝ) ≤ (N_z : ℝ) := by exact_mod_cast hNz_pos
                  linarith
                linarith [Real.log_nonneg this]
              have hmul1 : 16 * Real.sqrt (N_z : ℝ) ≤ 16 * (2 * Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hsqrt_Nz (by norm_num)
              exact mul_le_mul hmul1 hlog_Nz hnn_log (by positivity)
          _ = 128 / L ^ 9 := by
              field_simp [hsZZ_pos.ne', hL_pos.ne']; ring
      rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg q))]
      exact mul_le_mul_of_nonneg_left hinner (div_nonneg zero_le_one (Nat.cast_nonneg q))
    have hhar_le : (∑ q ∈ Finset.Icc (1 : ℕ) G₂, (1 : ℝ) / (q : ℝ)) ≤ 5 * L := by
      have hG₂_pos_r : (0 : ℝ) < (G₂ : ℝ) := by exact_mod_cast hG₂_pos
      calc (∑ q ∈ Finset.Icc (1 : ℕ) G₂, (1 : ℝ) / (q : ℝ))
          ≤ 1 + Real.log (G₂ : ℝ) := harmonic_Icc_le_one_add_log hG₂_pos
        _ ≤ 1 + Real.log (B ^ 4) := add_le_add le_rfl (Real.log_le_log hG₂_pos_r hG₂_B)
        _ = 1 + 4 * L := by dsimp [L]; rw [Real.log_pow]; norm_num
        _ ≤ 5 * L := by linarith
    have h640 : (640 : ℝ) / L ^ 8 ≤ 1 := by
      rw [div_le_one (pow_pos hL_pos 8)]
      calc (640 : ℝ) ≤ (32 : ℝ) ^ 8 := by norm_num
        _ ≤ L ^ 8 := pow_le_pow_left₀ (by norm_num) hL_ge32 8
    calc |(∑ q ∈ Finset.Icc (1 : ℕ) G₂,
            ((1 : ℝ) / (q : ℝ)) *
              (∑ u ∈ Finset.Icc (max (U_cut + 1) ((G₁ + q - 1) / q)) (G₂ / q),
                (chiZ (z.1 * z.2) u : ℝ) / (u : ℝ)))|
        ≤ ∑ q ∈ Finset.Icc (1 : ℕ) G₂,
            |((1 : ℝ) / (q : ℝ)) *
              (∑ u ∈ Finset.Icc (max (U_cut + 1) ((G₁ + q - 1) / q)) (G₂ / q),
                (chiZ (z.1 * z.2) u : ℝ) / (u : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Finset.Icc (1 : ℕ) G₂, ((1 : ℝ) / (q : ℝ)) * (128 / L ^ 9) :=
          Finset.sum_le_sum hq_bound
      _ = (∑ q ∈ Finset.Icc (1 : ℕ) G₂, (1 : ℝ) / (q : ℝ)) * (128 / L ^ 9) := by
          rw [← Finset.sum_mul]
      _ ≤ (5 * L) * (128 / L ^ 9) :=
          mul_le_mul_of_nonneg_right hhar_le (by positivity)
      _ = 640 / L ^ 8 := by field_simp [hL_pos.ne']; ring
      _ ≤ 1 := h640

private lemma pieceC_pointwise_le_six (D : ℤ) {G₁ G₂ : ℕ}
    (hG₁ : 1 ≤ G₁) (hG₂ : G₂ ≤ 2 * G₁) (M : ℕ) :
    |(∑ u ∈ (Finset.Icc (1 : ℕ) M).filter (fun u => ¬ Odd u ∨ IsSquare u),
        (chiZ D u : ℝ) * (wHar G₁ G₂ u / (u : ℝ)))| ≤ 6 := by
  let S_all := (Finset.Icc (1 : ℕ) M).filter (fun u => ¬ Odd u ∨ IsSquare u)
  let S_sq := (Finset.Icc (1 : ℕ) M).filter IsSquare
  have hsum_eq :
      (∑ u ∈ S_all, (chiZ D u : ℝ) * (wHar G₁ G₂ u / (u : ℝ))) =
        ∑ u ∈ S_sq, (chiZ D u : ℝ) * (wHar G₁ G₂ u / (u : ℝ)) := by
    symm
    refine Finset.sum_subset (fun u hu => ?_) (fun u hu hnot => ?_)
    · obtain ⟨hu_icc, hsq⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hu_icc, Or.inr hsq⟩
    · obtain ⟨hu_icc, hor⟩ := Finset.mem_filter.mp hu
      have hn_sq : ¬ IsSquare u := fun hsq => hnot (Finset.mem_filter.mpr ⟨hu_icc, hsq⟩)
      rcases hor with heven | hsq
      · rw [chiZ_eq_zero_of_even D heven]; simp
      · exact False.elim (hn_sq hsq)
  rw [hsum_eq]
  have hsub_img : S_sq ⊆ (Finset.Icc (1 : ℕ) M).image (fun s => s * s) := by
    intro u hu
    obtain ⟨hu_icc, ⟨s, rfl⟩⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1, huM⟩ := Finset.mem_Icc.mp hu_icc
    have hs1 : 1 ≤ s := by
      by_contra h0; have hs0 : s = 0 := by omega
      rw [hs0] at hu1; omega
    have hsM : s ≤ M := (Nat.le_mul_of_pos_right s hs1).trans huM
    exact Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs1, hsM⟩, rfl⟩
  have hinj_sq : Set.InjOn (fun s : ℕ => s * s) (Finset.Icc (1 : ℕ) M : Set ℕ) := by
    intro s₁ _ s₂ _ heq
    dsimp only at heq
    nlinarith
  calc |(∑ u ∈ S_sq, (chiZ D u : ℝ) * (wHar G₁ G₂ u / (u : ℝ)))|
      ≤ ∑ u ∈ S_sq, |(chiZ D u : ℝ) * (wHar G₁ G₂ u / (u : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ S_sq, (2 : ℝ) / (u : ℝ) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
        obtain ⟨hw_nn, hw_le2⟩ := wHar_nonneg_and_le_two hG₁ hG₂ hu1
        have habs_u : |(u : ℝ)| = (u : ℝ) := abs_of_nonneg (Nat.cast_nonneg u)
        rw [abs_mul, abs_div, abs_of_nonneg hw_nn, habs_u]
        calc |(chiZ D u : ℝ)| * (wHar G₁ G₂ u / (u : ℝ))
            ≤ 1 * (2 / (u : ℝ)) :=
              mul_le_mul (abs_chiZ_le_one D u)
                (div_le_div_of_nonneg_right hw_le2 (Nat.cast_nonneg u))
                (div_nonneg hw_nn (Nat.cast_nonneg u)) zero_le_one
          _ = (2 : ℝ) / (u : ℝ) := one_mul _
    _ ≤ ∑ u ∈ (Finset.Icc (1 : ℕ) M).image (fun s : ℕ => s * s), (2 : ℝ) / (u : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ =>
          div_nonneg (by norm_num) (Nat.cast_nonneg _)
    _ = ∑ s ∈ Finset.Icc (1 : ℕ) M, (2 : ℝ) / ((s * s : ℕ) : ℝ) :=
        Finset.sum_image hinj_sq
    _ ≤ ∑ s ∈ Finset.Icc (1 : ℕ) M, 2 * ((1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        have hsr_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le zero_lt_one hsr
        have hsqrt_le : Real.sqrt (s : ℝ) ≤ (s : ℝ) := by
          have : (Real.sqrt (s : ℝ)) ^ 2 ≤ (s : ℝ) ^ 2 := by
            rw [Real.sq_sqrt hsr_pos.le]; nlinarith
          exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) hsr_pos.le this
        rw [Nat.cast_mul]
        calc (2 : ℝ) / ((s : ℝ) * (s : ℝ))
            ≤ (2 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num)
                (mul_pos hsr_pos (Real.sqrt_pos.mpr hsr_pos))
                (mul_le_mul_of_nonneg_left hsqrt_le hsr_pos.le)
          _ = 2 * ((1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) := by ring
    _ = 2 * (∑ s ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * 3 := mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three M) (by norm_num)
    _ = 6 := by norm_num

private lemma isSquare_natAbs_of_coprime_mul {z : ℤ × ℤ}
    (hcop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    (hsq : IsSquare (z.1 * z.2)) :
    IsSquare z.1.natAbs ∧ IsSquare z.2.natAbs := by
  obtain ⟨r, hr⟩ := hsq
  set a := z.1.natAbs
  set b := z.2.natAbs
  set c := r.natAbs
  have ha_pos : 1 ≤ a := Int.natAbs_pos.mpr hz1
  have hb_pos : 1 ≤ b := Int.natAbs_pos.mpr hz2
  have hab : a * b = c * c := by
    rw [← Int.natAbs_mul, hr, Int.natAbs_mul]
  have hcop_ab : Nat.Coprime a b := hcop
  have hc_dvd : c ∣ a * b := ⟨c, hab⟩
  set s₁ := Nat.gcd c a
  set s₂ := Nat.gcd c b
  have hs_mul : s₁ * s₂ = c := gcd_mul_of_coprime_dvd hcop_ab hc_dvd
  have hab_s : a * b = (s₁ * s₁) * (s₂ * s₂) := by
    rw [hab, ← hs_mul]; ring
  have hcop_s1_b : Nat.Coprime (s₁ * s₁) b := by
    have h1 : Nat.Coprime s₁ b := hcop_ab.coprime_dvd_left (Nat.gcd_dvd_right c a)
    exact h1.mul_left h1
  have hcop_s2_a : Nat.Coprime (s₂ * s₂) a := by
    have h2 : Nat.Coprime s₂ a := hcop_ab.symm.coprime_dvd_left (Nat.gcd_dvd_right c b)
    exact h2.mul_left h2
  have hs1_dvd : s₁ * s₁ ∣ a :=
    hcop_s1_b.dvd_of_dvd_mul_right ⟨s₂ * s₂, hab_s⟩
  have hs2_dvd : s₂ * s₂ ∣ b :=
    hcop_s2_a.dvd_of_dvd_mul_left ⟨s₁ * s₁, by linarith⟩
  have hs1_le : s₁ * s₁ ≤ a := Nat.le_of_dvd ha_pos hs1_dvd
  have hs2_le : s₂ * s₂ ≤ b := Nat.le_of_dvd hb_pos hs2_dvd
  have hab_pos : 1 ≤ a * b := Nat.mul_pos ha_pos hb_pos
  have hs1_pos : 1 ≤ s₁ * s₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hab_s; linarith
  have hs2_pos : 1 ≤ s₂ * s₂ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hab_s; linarith
  have ha_eq : a = s₁ * s₁ := by nlinarith
  have hb_eq : b = s₂ * s₂ := by nlinarith
  exact ⟨⟨s₁, ha_eq⟩, ⟨s₂, hb_eq⟩⟩

private def zRelSet (Z₁ Z₀ : ℕ) : Finset (ℤ × ℤ) :=
  (intBox2 (2 * Z₀)).filter fun z =>
    Int.gcd z.1 z.2 = 1 ∧ Z₁ ≤ z.1.natAbs ∧ z.1.natAbs < 2 * Z₁ ∧
      z.1.natAbs ≤ z.2.natAbs ∧ Z₀ ≤ z.2.natAbs ∧ z.2.natAbs < 2 * Z₀

private lemma sum_inv_sqrt_zRel_isSquare_le {Z₁ Z₀ : ℕ} (hZ₁ : 1 ≤ Z₁) (hZ₀ : 1 ≤ Z₀) :
    (∑ z ∈ (zRelSet Z₁ Z₀).filter (fun z => IsSquare (z.1 * z.2)),
      (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) ≤ 8 := by
  let S_sq := (zRelSet Z₁ Z₀).filter (fun z => IsSquare (z.1 * z.2))
  let Grid := Finset.Icc (1 : ℕ) (Nat.sqrt (2 * Z₁)) ×ˢ Finset.Icc (1 : ℕ) (Nat.sqrt (2 * Z₀))
  let signs (p : ℕ × ℕ) : Finset (ℤ × ℤ) :=
    {(((p.1 * p.1 : ℕ) : ℤ), ((p.2 * p.2 : ℕ) : ℤ)),
     (((p.1 * p.1 : ℕ) : ℤ), -((p.2 * p.2 : ℕ) : ℤ)),
     (-((p.1 * p.1 : ℕ) : ℤ), ((p.2 * p.2 : ℕ) : ℤ)),
     (-((p.1 * p.1 : ℕ) : ℤ), -((p.2 * p.2 : ℕ) : ℤ))}
  have hsub : S_sq ⊆ Grid.biUnion signs := by
    intro z hz
    obtain ⟨hz_rel, hsq⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, hcop, hz1_lo, hz1_hi, _, hz2_lo, hz2_hi⟩ := Finset.mem_filter.mp hz_rel
    have hz1 : z.1 ≠ 0 := fun h0 => by simp [h0] at hz1_lo; omega
    have hz2 : z.2 ≠ 0 := fun h0 => by simp [h0] at hz2_lo; omega
    obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := isSquare_natAbs_of_coprime_mul hcop hz1 hz2 hsq
    have hs₁_pos : 1 ≤ s₁ := by
      by_contra h0; have h : s₁ = 0 := by omega
      rw [h] at hs₁; omega
    have hs₂_pos : 1 ≤ s₂ := by
      by_contra h0; have h : s₂ = 0 := by omega
      rw [h] at hs₂; omega
    have hs₁_hi : s₁ ≤ Nat.sqrt (2 * Z₁) :=
      Nat.le_sqrt.mpr (by rw [← hs₁]; exact hz1_hi.le)
    have hs₂_hi : s₂ ≤ Nat.sqrt (2 * Z₀) :=
      Nat.le_sqrt.mpr (by rw [← hs₂]; exact hz2_hi.le)
    refine Finset.mem_biUnion.mpr ⟨(s₁, s₂),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs₁_pos, hs₁_hi⟩,
        Finset.mem_Icc.mpr ⟨hs₂_pos, hs₂_hi⟩⟩, ?_⟩
    dsimp [signs]
    rcases z with ⟨z₁, z₂⟩
    dsimp at hs₁ hs₂
    rcases Int.natAbs_eq z₁ with h1 | h1 <;> rcases Int.natAbs_eq z₂ with h2 | h2
    · rw [h1, h2, hs₁, hs₂]; simp
    · rw [h1, h2, hs₁, hs₂]; simp
    · rw [h1, h2, hs₁, hs₂]; simp
    · rw [h1, h2, hs₁, hs₂]; simp
  have hcard_le : (S_sq.card : ℝ) ≤ 8 * Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) := by
    have hnat : S_sq.card ≤ 4 * (Nat.sqrt (2 * Z₁) * Nat.sqrt (2 * Z₀)) := by
      calc S_sq.card
          ≤ (Grid.biUnion signs).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ Grid, (signs p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ Grid, 4 := Finset.sum_le_sum fun p _ => by
            dsimp [signs]
            exact (Finset.card_insert_le _ _).trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
                (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
        _ = 4 * Grid.card := by simp [mul_comm]
        _ = 4 * (Nat.sqrt (2 * Z₁) * Nat.sqrt (2 * Z₀)) := by
            dsimp [Grid]; rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; simp
    have h1 : (Nat.sqrt (2 * Z₁) : ℝ) ≤ Real.sqrt (2 * (Z₁ : ℝ)) := by
      have hsq : ((Nat.sqrt (2 * Z₁) : ℝ) ^ 2) ≤ 2 * (Z₁ : ℝ) := by
        have := Nat.sqrt_le (2 * Z₁)
        have hc : ((Nat.sqrt (2 * Z₁) * Nat.sqrt (2 * Z₁) : ℕ) : ℝ) ≤ ((2 * Z₁ : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at hc; linarith [show (Nat.sqrt (2 * Z₁) : ℝ) ^ 2 =
          (Nat.sqrt (2 * Z₁) : ℝ) * (Nat.sqrt (2 * Z₁) : ℝ) by ring]
      exact (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hsq
    have h2 : (Nat.sqrt (2 * Z₀) : ℝ) ≤ Real.sqrt (2 * (Z₀ : ℝ)) := by
      have hsq : ((Nat.sqrt (2 * Z₀) : ℝ) ^ 2) ≤ 2 * (Z₀ : ℝ) := by
        have := Nat.sqrt_le (2 * Z₀)
        have hc : ((Nat.sqrt (2 * Z₀) * Nat.sqrt (2 * Z₀) : ℕ) : ℝ) ≤ ((2 * Z₀ : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at hc; linarith [show (Nat.sqrt (2 * Z₀) : ℝ) ^ 2 =
          (Nat.sqrt (2 * Z₀) : ℝ) * (Nat.sqrt (2 * Z₀) : ℝ) by ring]
      exact (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hsq
    calc (S_sq.card : ℝ)
        ≤ 4 * ((Nat.sqrt (2 * Z₁) : ℝ) * (Nat.sqrt (2 * Z₀) : ℝ)) := by
          have hc : (S_sq.card : ℝ) ≤ ((4 * (Nat.sqrt (2 * Z₁) * Nat.sqrt (2 * Z₀)) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at hc; exact hc
      _ ≤ 4 * (Real.sqrt (2 * (Z₁ : ℝ)) * Real.sqrt (2 * (Z₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
      _ = 4 * Real.sqrt ((2 * (Z₁ : ℝ)) * (2 * (Z₀ : ℝ))) := by
          rw [← Real.sqrt_mul (by positivity)]
      _ = 8 * Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) := by
          have : (2 * (Z₁ : ℝ)) * (2 * (Z₀ : ℝ)) = (2 : ℝ) ^ 2 * ((Z₁ * Z₀ : ℕ) : ℝ) := by
            push_cast; ring
          rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hsZZ_pos : 0 < Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hZ₁ hZ₀)
  calc (∑ z ∈ S_sq, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))
      ≤ ∑ _z ∈ S_sq, ((1 : ℝ) / Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun z hz => ?_
        obtain ⟨hz_rel, _⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, _, hz1_lo, _, _, hz2_lo, _⟩ := Finset.mem_filter.mp hz_rel
        have hmul_le : Z₁ * Z₀ ≤ (z.1 * z.2).natAbs := by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul hz1_lo hz2_lo
        exact one_div_le_one_div_of_le hsZZ_pos (Real.sqrt_le_sqrt (by exact_mod_cast hmul_le))
    _ = (S_sq.card : ℝ) * ((1 : ℝ) / Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (8 * Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) * ((1 : ℝ) / Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (div_nonneg zero_le_one hsZZ_pos.le)
    _ = 8 := by field_simp [hsZZ_pos.ne']

private lemma gcd_mul_eq_eGood_gcd_mul {b a c : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hcop : Nat.Coprime a c) :
    Nat.gcd b (a * c) = Nat.gcd (eGood c b) a * Nat.gcd b c := by
  have hcop_bad : Nat.Coprime (eBad c b) a := by
    refine Nat.coprime_of_dvd' fun p hp hp_bad hp_a => ?_
    have hp_mem : p ∈ (eBad c b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hp_bad, by have := eBad_pos c b; omega⟩
    have hp_c : p ∣ c := Nat.dvd_of_mem_primeFactors (primeFactors_eBad_subset hc hp_mem)
    have hp_gcd : p ∣ Nat.gcd a c := Nat.dvd_gcd hp_a hp_c
    rwa [hcop.gcd_eq_one] at hp_gcd
  have hgcd_a : Nat.gcd b a = Nat.gcd (eGood c b) a := by
    apply Nat.dvd_antisymm
    · have hd_b : Nat.gcd b a ∣ eBad c b * eGood c b := by
        rw [eBad_mul_eGood hb]; exact Nat.gcd_dvd_left b a
      have hcop_g : Nat.Coprime (Nat.gcd b a) (eBad c b) :=
        hcop_bad.symm.coprime_dvd_left (Nat.gcd_dvd_right b a)
      exact Nat.dvd_gcd (hcop_g.dvd_of_dvd_mul_left hd_b) (Nat.gcd_dvd_right b a)
    · have hd_b : eGood c b ∣ b := ⟨eBad c b, by rw [mul_comm, eBad_mul_eGood hb]⟩
      exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hd_b) (Nat.gcd_dvd_right _ _)
  rw [← hgcd_a]
  apply Nat.dvd_antisymm
  · have hd_ac : Nat.gcd b (a * c) ∣ a * c := Nat.gcd_dvd_right b (a * c)
    have hfact := gcd_mul_of_coprime_dvd hcop hd_ac
    rw [← hfact]
    exact Nat.mul_dvd_mul
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b (a * c)))
        (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b (a * c)))
        (Nat.gcd_dvd_right _ _))
  · have hcop_d : Nat.Coprime (Nat.gcd b a) (Nat.gcd b c) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right b a)).coprime_dvd_right (Nat.gcd_dvd_right b c)
    exact Nat.dvd_gcd
      (hcop_d.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left b a) (Nat.gcd_dvd_left b c))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right b a) (Nat.gcd_dvd_right b c))

private lemma primeFactors_subset_two_mul_iff_eGood {b a c : ℕ}
    (hb : 1 ≤ b) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    b.primeFactors ⊆ (2 * (a * c)).primeFactors ↔
      (eGood c b).primeFactors ⊆ insert 2 (Nat.gcd (eGood c b) a).primeFactors := by
  set b₂ := eBad c b
  set b₁ := eGood c b
  have hb_eq : b₂ * b₁ = b := eBad_mul_eGood hb
  have hb₁_pos : 1 ≤ b₁ := eGood_pos c b
  have hg₁_pos : 1 ≤ Nat.gcd b₁ a := Nat.gcd_pos_of_pos_left a hb₁_pos
  have h2ac_ne0 : 2 * (a * c) ≠ 0 := by positivity
  constructor
  · intro hpf p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_b₁ : p ∣ b₁ := Nat.dvd_of_mem_primeFactors hp
    have hp_b : p ∣ b := dvd_trans hp_b₁ ⟨b₂, by rw [mul_comm, hb_eq]⟩
    have hp_2ac : p ∣ 2 * (a * c) :=
      Nat.dvd_of_mem_primeFactors (hpf (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_b, by omega⟩))
    have hnc : ¬ p ∣ c := by
      intro hpc
      have hpg : p ∣ Nat.gcd b₁ c := Nat.dvd_gcd hp_b₁ hpc
      rw [(coprime_eGood c b).gcd_eq_one] at hpg
      exact hp_pr.not_dvd_one hpg
    rcases hp_pr.dvd_mul.mp hp_2ac with hp2 | hpac
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp hp2))
    · rcases hp_pr.dvd_mul.mp hpac with hpa | hpc
      · exact Finset.mem_insert.mpr (Or.inr
          (Nat.mem_primeFactors.mpr ⟨hp_pr, Nat.dvd_gcd hp_b₁ hpa, by omega⟩))
      · exact False.elim (hnc hpc)
  · intro hb₁_pf p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_b : p ∣ b₂ * b₁ := hb_eq.symm ▸ Nat.dvd_of_mem_primeFactors hp
    refine Nat.mem_primeFactors.mpr ⟨hp_pr, ?_, h2ac_ne0⟩
    rcases hp_pr.dvd_mul.mp hp_b with hpb₂ | hpb₁
    · have hp_c : p ∣ c := Nat.dvd_of_mem_primeFactors
        (primeFactors_eBad_subset hc (Nat.mem_primeFactors.mpr ⟨hp_pr, hpb₂, by have := eBad_pos c b; omega⟩))
      exact dvd_trans hp_c ⟨2 * a, by ring⟩
    · have hp_ins := hb₁_pf (Nat.mem_primeFactors.mpr ⟨hp_pr, hpb₁, by omega⟩)
      rcases Finset.mem_insert.mp hp_ins with rfl | hpg₁
      · exact ⟨a * c, rfl⟩
      · have hp_a : p ∣ a := dvd_trans (Nat.dvd_of_mem_primeFactors hpg₁) (Nat.gcd_dvd_right b₁ a)
        exact dvd_trans hp_a ⟨2 * c, by ring⟩

private lemma jacobiSym_sq_mul_right (a : ℤ) {u_sq k : ℕ} (hu : 1 ≤ u_sq) (hk : 1 ≤ k) :
    jacobiSym a (u_sq ^ 2 * k) =
      if Nat.Coprime a.natAbs u_sq then jacobiSym a k else 0 := by
  have : NeZero u_sq := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  have : NeZero (u_sq ^ 2) := ⟨by positivity⟩
  rw [jacobiSym.mul_right, sq, jacobiSym.mul_right, ← sq]
  split_ifs with hcop
  · have hgcd1 : Int.gcd a u_sq = 1 := hcop
    have hpm : jacobiSym a u_sq = 1 ∨ jacobiSym a u_sq = -1 :=
      jacobiSym.eq_one_or_neg_one hgcd1
    have hsq1 : (jacobiSym a u_sq) ^ 2 = 1 := by
      rcases hpm with h | h <;> rw [h] <;> norm_num
    rw [hsq1, one_mul]
  · have h0 : jacobiSym a u_sq = 0 :=
      jacobiSym.eq_zero_iff.mpr ⟨by omega, hcop⟩
    rw [h0]; simp

def divisorsPow128Const : ℝ :=
  (exists_divisors_pow_le_real 128 (by omega)).choose

lemma divisorsPow128Const_ge_one : 1 ≤ divisorsPow128Const :=
  (exists_divisors_pow_le_real 128 (by omega)).choose_spec.1

def q32 (x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x))))

lemma q32_nonneg (x : ℝ) : 0 ≤ q32 x :=
  Real.sqrt_nonneg _

lemma q32_pow_32 {x : ℝ} (hx : 0 ≤ x) : (q32 x) ^ 32 = x := by
  unfold q32
  have h1 : (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x))))) ^ 32 =
      (((((Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x))))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
    ring
  rw [h1, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

lemma q32_pow_8 (x : ℝ) : (q32 x) ^ 8 = Real.sqrt (Real.sqrt x) := by
  unfold q32
  have h1 : (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x))))) ^ 8 =
      (((Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x))))) ^ 2) ^ 2) ^ 2 := by
    ring
  rw [h1, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Real.sqrt_nonneg _)]

private def sqPart (u : ℕ) : ℕ :=
  (exists_sq_mul_squarefree u).choose

private def sqfPart (u : ℕ) : ℕ :=
  (exists_sq_mul_squarefree u).choose_spec.choose

private lemma sqPart_mul_sqfPart (u : ℕ) :
    (sqPart u) ^ 2 * sqfPart u = u ∧ Squarefree (sqfPart u) :=
  (exists_sq_mul_squarefree u).choose_spec.choose_spec

private lemma sqPart_and_sqfPart_props {u : ℕ} (hu : 1 ≤ u) (hodd : Odd u) (hnsq : ¬ IsSquare u) :
    1 ≤ sqPart u ∧ 2 ≤ sqfPart u ∧ Odd (sqfPart u) ∧ Squarefree (sqfPart u) := by
  obtain ⟨heq, hsqf⟩ := sqPart_mul_sqfPart u
  set s₀ := sqPart u
  set k₀ := sqfPart u
  have hs_pos : 1 ≤ s₀ := by
    by_contra h0; have h : s₀ = 0 := by omega
    rw [h] at heq; simp at heq; omega
  have hk_pos : 1 ≤ k₀ := by
    by_contra h0; have h : k₀ = 0 := by omega
    rw [h, mul_zero] at heq; omega
  have hk_ne1 : k₀ ≠ 1 := by
    intro h1
    apply hnsq
    refine ⟨s₀, ?_⟩
    calc u = s₀ ^ 2 * k₀ := heq.symm
      _ = s₀ * s₀ := by rw [h1]; ring
  have hk_odd : Odd k₀ := (Nat.odd_mul.mp (heq ▸ hodd)).2
  exact ⟨hs_pos, by omega, hk_odd, hsqf⟩

private lemma sum_odd_not_isSquare_sqrt_sqf_div_le {G₁ G₂ : ℕ}
    (hG₁ : 1 ≤ G₁) (hG₂ : G₂ ≤ 2 * G₁) (M_u : ℕ) :
    (∑ u ∈ (Finset.Icc (1 : ℕ) M_u).filter (fun u => Odd u ∧ ¬ IsSquare u),
      (wHar G₁ G₂ u / (u : ℝ)) * Real.sqrt (sqfPart u : ℝ)) ≤
      12 * Real.sqrt (M_u : ℝ) := by
  let U_set := (Finset.Icc (1 : ℕ) M_u).filter (fun u => Odd u ∧ ¬ IsSquare u)
  let Grid := Finset.Icc (1 : ℕ) M_u ×ˢ Finset.Icc (1 : ℕ) M_u
  let wt (p : ℕ × ℕ) : ℝ :=
    ((2 : ℝ) / ((p.1 : ℝ) ^ 2)) * ((1 : ℝ) / Real.sqrt (p.2 : ℝ))
  have hwt_nn : ∀ p : ℕ × ℕ, 0 ≤ wt p := fun _ =>
    mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
      (div_nonneg zero_le_one (Real.sqrt_nonneg _))
  have hinj : Set.InjOn (fun u : ℕ => (sqPart u, sqfPart u)) (U_set : Set ℕ) := by
    intro u₁ _ u₂ _ heq
    dsimp only at heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    rw [← (sqPart_mul_sqfPart u₁).1, ← (sqPart_mul_sqfPart u₂).1, h1, h2]
  have hmem_grid : ∀ u ∈ U_set, (sqPart u, sqfPart u) ∈ Grid := by
    intro u hu
    obtain ⟨hu_icc, hodd, hnsq⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1, huM⟩ := Finset.mem_Icc.mp hu_icc
    obtain ⟨hs1, hk2, _, _⟩ := sqPart_and_sqfPart_props hu1 hodd hnsq
    have heq := (sqPart_mul_sqfPart u).1
    have hs_le : sqPart u ≤ M_u := by
      have h1 : sqPart u ≤ (sqPart u) ^ 2 := by nlinarith
      have h2 : (sqPart u) ^ 2 ≤ (sqPart u) ^ 2 * sqfPart u :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hk_le : sqfPart u ≤ M_u := by
      have h1 : sqfPart u ≤ (sqPart u) ^ 2 * sqfPart u :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hs_le⟩,
      Finset.mem_Icc.mpr ⟨by omega, hk_le⟩⟩
  have hpt : ∀ u ∈ U_set,
      (wHar G₁ G₂ u / (u : ℝ)) * Real.sqrt (sqfPart u : ℝ) ≤ wt (sqPart u, sqfPart u) := by
    intro u hu
    obtain ⟨hu_icc, hodd, hnsq⟩ := Finset.mem_filter.mp hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    obtain ⟨_, hw2⟩ := wHar_nonneg_and_le_two hG₁ hG₂ hu1
    obtain ⟨hs1, hk2, _, _⟩ := sqPart_and_sqfPart_props hu1 hodd hnsq
    have heq := (sqPart_mul_sqfPart u).1
    set s₀ := sqPart u
    set k₀ := sqfPart u
    have hs_r : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs1
    have hk_r : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
    have hsk : 0 < Real.sqrt (k₀ : ℝ) := Real.sqrt_pos.mpr hk_r
    have hu_cast : (u : ℝ) = ((s₀ : ℝ) ^ 2) * (Real.sqrt (k₀ : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hk_r.le]
      have : (u : ℝ) = (((s₀ ^ 2 * k₀ : ℕ) : ℝ)) := by rw [heq]
      rw [this]; push_cast; ring
    calc (wHar G₁ G₂ u / (u : ℝ)) * Real.sqrt (k₀ : ℝ)
        ≤ ((2 : ℝ) / (u : ℝ)) * Real.sqrt (k₀ : ℝ) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hw2 (Nat.cast_nonneg u)) hsk.le
      _ = ((2 : ℝ) / (((s₀ : ℝ) ^ 2) * (Real.sqrt (k₀ : ℝ)) ^ 2)) *
            Real.sqrt (k₀ : ℝ) := by rw [hu_cast]
      _ = wt (s₀, k₀) := by
          dsimp [wt]; field_simp [hs_r.ne', hsk.ne']
  have hsum_s : (∑ s ∈ Finset.Icc (1 : ℕ) M_u, (2 : ℝ) / ((s : ℝ) ^ 2)) ≤ 6 := by
    calc (∑ s ∈ Finset.Icc (1 : ℕ) M_u, (2 : ℝ) / ((s : ℝ) ^ 2))
        ≤ ∑ s ∈ Finset.Icc (1 : ℕ) M_u, 2 * ((1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
          have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
          have hsr_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le zero_lt_one hsr
          have hsqrt_le : Real.sqrt (s : ℝ) ≤ (s : ℝ) := by
            have : (Real.sqrt (s : ℝ)) ^ 2 ≤ (s : ℝ) ^ 2 := by
              rw [Real.sq_sqrt hsr_pos.le]; nlinarith
            exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) hsr_pos.le this
          calc (2 : ℝ) / ((s : ℝ) ^ 2) = (2 : ℝ) / ((s : ℝ) * (s : ℝ)) := by ring
            _ ≤ (2 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ)) :=
                div_le_div_of_nonneg_left (by norm_num)
                  (mul_pos hsr_pos (Real.sqrt_pos.mpr hsr_pos))
                  (mul_le_mul_of_nonneg_left hsqrt_le hsr_pos.le)
            _ = 2 * ((1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) := by ring
      _ = 2 * (∑ s ∈ Finset.Icc (1 : ℕ) M_u, (1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * 3 := mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three M_u) (by norm_num)
      _ = 6 := by norm_num
  calc (∑ u ∈ U_set, (wHar G₁ G₂ u / (u : ℝ)) * Real.sqrt (sqfPart u : ℝ))
      ≤ ∑ u ∈ U_set, wt (sqPart u, sqfPart u) := Finset.sum_le_sum hpt
    _ = ∑ p ∈ U_set.image (fun u => (sqPart u, sqfPart u)), wt p :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ Grid, wt p :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => by rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩; exact hmem_grid u hu)
          (fun p _ _ => hwt_nn p)
    _ = (∑ s ∈ Finset.Icc (1 : ℕ) M_u, (2 : ℝ) / ((s : ℝ) ^ 2)) *
          (∑ k ∈ Finset.Icc (1 : ℕ) M_u, (1 : ℝ) / Real.sqrt (k : ℝ)) := by
        dsimp [Grid, wt]
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
    _ ≤ 6 * (2 * Real.sqrt (M_u : ℝ)) :=
        mul_le_mul hsum_s (sum_inv_sqrt_Icc_le M_u)
          (Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
          (by norm_num)
    _ = 12 * Real.sqrt (M_u : ℝ) := by ring

private lemma abs_sum_z1_fiber_chiZ_div_sqrt_le
    {Z₁ Z₀ : ℕ} (hZ₁ : 1 ≤ Z₁) (hZ₀ : 1 ≤ Z₀)
    {z₂ : ℤ} (hz₂_lo : Z₀ ≤ z₂.natAbs) (hz₂_hi : z₂.natAbs < 2 * Z₀)
    {b₁ g₁ : ℕ} (hb₁_pos : 1 ≤ b₁) (hb₁_le : b₁ ≤ Z₀)
    (hcop_b1 : Nat.Coprime b₁ z₂.natAbs) (hg₁_div : g₁ ∣ b₁)
    {u : ℕ} (hu_pos : 1 ≤ u) (hu_odd : Odd u) (hu_nsq : ¬ IsSquare u)
    (hu_le : (u : ℝ) ≤ 4 * (Z₀ : ℝ) ^ 2) :
    let Z₁_g := (Finset.Icc (-(2 * Z₀ : ℤ)) (2 * Z₀ : ℤ)).filter fun z₁ =>
      Int.gcd z₁ z₂ = 1 ∧ Z₁ ≤ z₁.natAbs ∧ z₁.natAbs < 2 * Z₁ ∧
        z₁.natAbs ≤ z₂.natAbs ∧ Nat.gcd b₁ z₁.natAbs = g₁
    |(∑ z₁ ∈ Z₁_g, (chiZ (z₁ * z₂) u : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))| ≤
      (4 * divisorsPow128Const * q32 (Z₀ : ℝ)) *
        Real.sqrt (sqfPart u : ℝ) * (1 + Real.log (u : ℝ)) /
          Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) := by
  intro Z₁_g
  have hg₁_pos : 1 ≤ g₁ := Nat.pos_of_dvd_of_pos hg₁_div hb₁_pos
  have hcop_g1_z2 : Nat.Coprime g₁ z₂.natAbs := hcop_b1.coprime_dvd_left hg₁_div
  obtain ⟨hs_pos, hk_ge2, hk_odd, hk_sqf⟩ := sqPart_and_sqfPart_props hu_pos hu_odd hu_nsq
  have hu_eq := (sqPart_mul_sqfPart u).1
  set u_sq := sqPart u
  set k := sqfPart u
  let N₁ : ℕ := (Z₁ + g₁ - 1) / g₁
  let N₂ : ℕ := (min (2 * Z₁ - 1) z₂.natAbs) / g₁
  have hN₁_pos : 1 ≤ N₁ := Nat.div_pos (by omega) hg₁_pos
  let q_b1 : ℕ := b₁ / g₁
  have hq_b1_eq : g₁ * q_b1 = b₁ := Nat.mul_div_cancel' hg₁_div
  have hq_b1_pos : 1 ≤ q_b1 := Nat.div_pos (Nat.le_of_dvd hb₁_pos hg₁_div) hg₁_pos
  let M₀ : ℕ := q_b1 * z₂.natAbs
  have hM₀_pos : 1 ≤ M₀ := Nat.mul_pos hq_b1_pos (hZ₀.trans hz₂_lo)
  let N_cop := (Finset.Icc N₁ N₂).filter (fun n => Nat.Coprime n M₀)
  let Z₁_pos := Z₁_g.filter (fun z₁ => 0 < z₁)
  let Z₁_neg := Z₁_g.filter (fun z₁ => z₁ < 0)
  have hsplit_sign : Z₁_g = Z₁_pos ∪ Z₁_neg := by
    ext z₁; simp only [Z₁_pos, Z₁_neg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz
      have hne0 : z₁ ≠ 0 := by
        have hlo := (Finset.mem_filter.mp hz).2.2.1
        intro h0; simp [h0] at hlo; omega
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inr ⟨hz, hlt⟩
      · exact Or.inl ⟨hz, hgt⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hdisj_sign : Disjoint Z₁_pos Z₁_neg := by
    rw [Finset.disjoint_left]; intro z₁ h1 h2
    have l1 := (Finset.mem_filter.mp h1).2
    have l2 := (Finset.mem_filter.mp h2).2
    omega
  have hmem_Ncop_iff : ∀ n : ℕ,
      n ∈ N_cop ↔
        (Z₁ ≤ g₁ * n ∧ g₁ * n < 2 * Z₁ ∧ g₁ * n ≤ z₂.natAbs ∧
          Nat.Coprime (g₁ * n) z₂.natAbs ∧ Nat.gcd b₁ (g₁ * n) = g₁) := by
    intro n
    simp only [N_cop, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, hcopM⟩
      have hlo : Z₁ ≤ g₁ * n := by
        have hlt : Z₁ + g₁ - 1 < N₁ * g₁ + g₁ := Nat.lt_div_mul_add hg₁_pos
        have hmul : N₁ * g₁ ≤ n * g₁ := Nat.mul_le_mul_right g₁ hn1
        have : n * g₁ = g₁ * n := mul_comm n g₁
        omega
      have hhi_min : g₁ * n ≤ min (2 * Z₁ - 1) z₂.natAbs := by
        calc g₁ * n = n * g₁ := mul_comm g₁ n
          _ ≤ N₂ * g₁ := Nat.mul_le_mul_right g₁ hn2
          _ ≤ min (2 * Z₁ - 1) z₂.natAbs := Nat.div_mul_le_self _ g₁
      have hhi1 : g₁ * n < 2 * Z₁ := by
        have := hhi_min.trans (min_le_left _ _)
        omega
      have hhi2 : g₁ * n ≤ z₂.natAbs := hhi_min.trans (min_le_right _ _)
      have hcop_q : Nat.Coprime n q_b1 := hcopM.coprime_dvd_right (dvd_mul_right q_b1 _)
      have hcop_z2 : Nat.Coprime n z₂.natAbs := hcopM.coprime_dvd_right (dvd_mul_left z₂.natAbs _)
      refine ⟨hlo, hhi1, hhi2, hcop_g1_z2.mul_left hcop_z2, ?_⟩
      rw [← hq_b1_eq, Nat.gcd_mul_left, hcop_q.symm.gcd_eq_one, mul_one]
    · rintro ⟨hlo, hhi1, hhi2, hcop_gn, hgcd_gn⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · dsimp [N₁]; rw [Nat.div_le_iff_le_mul_add_pred hg₁_pos]
        have : g₁ * n = n * g₁ := mul_comm g₁ n
        omega
      · dsimp [N₂]; refine (Nat.le_div_iff_mul_le hg₁_pos).mpr ?_
        rw [mul_comm n g₁]; exact le_min (by omega) hhi2
      · have hcop_z2 : Nat.Coprime n z₂.natAbs :=
          hcop_gn.coprime_dvd_left (dvd_mul_left n g₁)
        have hgcd1 : Nat.gcd q_b1 n = 1 := by
          have h := hgcd_gn
          rw [← hq_b1_eq, Nat.gcd_mul_left] at h
          exact Nat.eq_of_mul_eq_mul_left hg₁_pos (by rw [h, mul_one])
        have hcop_q : Nat.Coprime n q_b1 := Nat.Coprime.symm hgcd1
        exact hcop_q.mul_right hcop_z2
  have hsign_bound : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      |(∑ n ∈ N_cop,
          (chiZ ((ε * ((g₁ : ℤ) * (n : ℤ))) * z₂) u : ℝ) /
            Real.sqrt ((((ε * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs : ℝ)))| ≤
      (2 * divisorsPow128Const * q32 (Z₀ : ℝ)) *
        Real.sqrt (k : ℝ) * (1 + Real.log (u : ℝ)) /
          Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) := by
    intro ε hε
    have hε_abs : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> rfl
    let M_mod : ℕ := M₀ * u_sq
    have hM_mod_pos : 1 ≤ M_mod := Nat.mul_pos hM₀_pos hs_pos
    have hdiv_M : (M_mod.divisors.card : ℝ) ≤ 2 * divisorsPow128Const * q32 (Z₀ : ℝ) := by
      have husq_le : (u_sq : ℝ) ≤ 2 * (Z₀ : ℝ) := by
        have h1 : (u_sq : ℝ) ^ 2 ≤ (2 * (Z₀ : ℝ)) ^ 2 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          calc (u_sq : ℝ) ^ 2 ≤ (u_sq : ℝ) ^ 2 * (k : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hk1
            _ = (u : ℝ) := by rw [← hu_eq]; push_cast; ring
            _ ≤ 4 * (Z₀ : ℝ) ^ 2 := hu_le
            _ = (2 * (Z₀ : ℝ)) ^ 2 := by ring
        exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (by positivity) h1
      have hM_le : (M_mod : ℝ) ≤ 4 * (Z₀ : ℝ) ^ 4 := by
        have hq_le : (q_b1 : ℝ) ≤ (Z₀ : ℝ) := by
          have : q_b1 ≤ Z₀ := (Nat.div_le_self b₁ g₁).trans hb₁_le
          exact_mod_cast this
        have hz2_r : (z₂.natAbs : ℝ) ≤ 2 * (Z₀ : ℝ) := by exact_mod_cast hz₂_hi.le
        have hZ1_r : (1 : ℝ) ≤ (Z₀ : ℝ) := by exact_mod_cast hZ₀
        dsimp [M_mod, M₀]; push_cast
        calc (q_b1 : ℝ) * (z₂.natAbs : ℝ) * (u_sq : ℝ)
            ≤ (Z₀ : ℝ) * (2 * (Z₀ : ℝ)) * (2 * (Z₀ : ℝ)) :=
              mul_le_mul (mul_le_mul hq_le hz2_r (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                husq_le (Nat.cast_nonneg _) (by positivity)
          _ = 4 * (Z₀ : ℝ) ^ 3 := by ring
          _ ≤ 4 * (Z₀ : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ1_r (by omega)) (by norm_num)
      have h128 := (exists_divisors_pow_le_real 128 (by omega)).choose_spec.2 M_mod hM_mod_pos
      change (M_mod.divisors.card : ℝ) ^ 128 ≤ divisorsPow128Const * (M_mod : ℝ) at h128
      have hpow128 :
          (M_mod.divisors.card : ℝ) ^ 128 ≤
            (2 * divisorsPow128Const * q32 (Z₀ : ℝ)) ^ 128 := by
        have hq32_128 : (q32 (Z₀ : ℝ)) ^ 128 = (Z₀ : ℝ) ^ 4 := by
          calc (q32 (Z₀ : ℝ)) ^ 128 = ((q32 (Z₀ : ℝ)) ^ 32) ^ 4 := by ring
            _ = (Z₀ : ℝ) ^ 4 := by rw [q32_pow_32 (Nat.cast_nonneg Z₀)]
        have hC_pow : divisorsPow128Const ≤ divisorsPow128Const ^ 128 :=
          le_self_pow₀ divisorsPow128Const_ge_one (by omega)
        have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ 128 := by norm_num
        calc (M_mod.divisors.card : ℝ) ^ 128
            ≤ divisorsPow128Const * (4 * (Z₀ : ℝ) ^ 4) :=
              h128.trans (mul_le_mul_of_nonneg_left hM_le
                (le_trans zero_le_one divisorsPow128Const_ge_one))
          _ = (4 * divisorsPow128Const) * (Z₀ : ℝ) ^ 4 := by ring
          _ ≤ ((2 : ℝ) ^ 128 * divisorsPow128Const ^ 128) * (q32 (Z₀ : ℝ)) ^ 128 := by
              rw [hq32_128]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul h4_le hC_pow
                  (le_trans zero_le_one divisorsPow128Const_ge_one) (by positivity))
                (pow_nonneg (Nat.cast_nonneg Z₀) 4)
          _ = (2 * divisorsPow128Const * q32 (Z₀ : ℝ)) ^ 128 := by ring
      exact le_of_pow_le_pow_left₀ (by omega : 128 ≠ 0)
        (mul_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one divisorsPow128Const_ge_one))
          (q32_nonneg _)) hpow128
    have hZ_denom :
        Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) ≤
          Real.sqrt ((g₁ * z₂.natAbs : ℕ) : ℝ) * Real.sqrt (N₁ : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
      have hnat : Z₁ * Z₀ ≤ (g₁ * z₂.natAbs) * N₁ := by
        have hgN : Z₁ ≤ g₁ * N₁ := by
          have hlt : Z₁ + g₁ - 1 < N₁ * g₁ + g₁ := Nat.lt_div_mul_add hg₁_pos
          have : N₁ * g₁ = g₁ * N₁ := mul_comm N₁ g₁
          omega
        calc Z₁ * Z₀ ≤ (g₁ * N₁) * z₂.natAbs := Nat.mul_le_mul hgN hz₂_lo
          _ = (g₁ * z₂.natAbs) * N₁ := by ring
      exact Real.sqrt_le_sqrt (by exact_mod_cast hnat)
    have hsZZ_pos : 0 < Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hZ₁ hZ₀)
    have hsgz_pos : 0 < Real.sqrt ((g₁ * z₂.natAbs : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hg₁_pos (hZ₀.trans hz₂_lo))
    have hsN₁_pos : 0 < Real.sqrt (N₁ : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hN₁_pos)
    by_cases hcop_gu : Nat.Coprime (g₁ * z₂.natAbs) u_sq
    · let c_int : ℤ := ε * (g₁ : ℤ) * z₂
      let f_n (n : ℕ) : ℝ :=
        if Nat.Coprime n M_mod then (jacobiSym (c_int * (n : ℤ)) k : ℝ) else 0
      have hrewrite_sum :
          (∑ n ∈ N_cop,
            (chiZ ((ε * ((g₁ : ℤ) * (n : ℤ))) * z₂) u : ℝ) /
              Real.sqrt ((((ε * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs : ℝ))) =
          ((1 : ℝ) / Real.sqrt ((g₁ * z₂.natAbs : ℕ) : ℝ)) *
            (∑ n ∈ Finset.Icc N₁ N₂, f_n n / Real.sqrt (n : ℝ)) := by
        rw [Finset.mul_sum]
        dsimp [N_cop]
        rw [sum_filter_real (Finset.Icc N₁ N₂)]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hnatAbs : (((ε * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs) = (g₁ * z₂.natAbs) * n := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, hε_abs, one_mul,
            Int.natAbs_natCast, Int.natAbs_natCast]
          ring
        have hchi : chiZ ((ε * ((g₁ : ℤ) * (n : ℤ))) * z₂) u =
            if Nat.Coprime n u_sq then jacobiSym (c_int * (n : ℤ)) k else 0 := by
          rw [chiZ_eq_jacobiSym_of_odd _ hu_odd, ← hu_eq,
            jacobiSym_sq_mul_right _ hs_pos (by omega), hnatAbs]
          have hiff : Nat.Coprime ((g₁ * z₂.natAbs) * n) u_sq ↔ Nat.Coprime n u_sq :=
            ⟨fun h => h.coprime_dvd_left (dvd_mul_left n _), fun h => hcop_gu.mul_left h⟩
          have hmul_c : (ε * ((g₁ : ℤ) * (n : ℤ))) * z₂ = c_int * (n : ℤ) := by
            dsimp [c_int]; ring
          simp only [hiff, hmul_c]
        have hcop_iff : (Nat.Coprime n M₀ ∧ Nat.Coprime n u_sq) ↔ Nat.Coprime n M_mod :=
          ⟨fun ⟨h1, h2⟩ => h1.mul_right h2,
           fun h => ⟨h.coprime_dvd_right (dvd_mul_right M₀ u_sq),
             h.coprime_dvd_right (dvd_mul_left u_sq M₀)⟩⟩
        rw [hchi, hnatAbs, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
        dsimp [f_n]
        by_cases h1 : Nat.Coprime n M₀
        · by_cases h2 : Nat.Coprime n u_sq
          · have hm : Nat.Coprime n M_mod := hcop_iff.mp ⟨h1, h2⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
              ite_eq_left_of_eq_true _ _ (eq_true hm)]
            push_cast; ring
          · have hm : ¬ Nat.Coprime n M_mod := fun h => h2 (hcop_iff.mpr h).2
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
              ite_eq_right_of_eq_false _ _ (eq_false hm)]
            push_cast; ring
        · have hm : ¬ Nat.Coprime n M_mod := fun h => h1 (hcop_iff.mpr h).1
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false hm)]
          ring
      rw [hrewrite_sum, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hsgz_pos.le)]
      set B_max : ℝ := (M_mod.divisors.card : ℝ) * Real.sqrt (k : ℝ) * (1 + Real.log (k : ℝ))
      have hB_nn : 0 ≤ B_max :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
          (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))))
      have habel := abs_sum_div_sqrt_Icc_le f_n hN₁_pos N₂ hB_nn (fun A hA1 _ => by
        dsimp [f_n, B_max]
        rw [← Finset.sum_filter]
        exact abs_sum_jacobiSym_coprime_Icc_le hk_ge2 hk_odd hk_sqf c_int hM_mod_pos hN₁_pos A)
      have hlog_ku : 1 + Real.log (k : ℝ) ≤ 1 + Real.log (u : ℝ) := by
        have hk_le_u : (k : ℝ) ≤ (u : ℝ) := by
          have : k ≤ u := by
            rw [← hu_eq]; exact Nat.le_mul_of_pos_left k (pow_pos hs_pos 2)
          exact_mod_cast this
        exact add_le_add le_rfl
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) hk_le_u)
      have hB_le : B_max ≤
          (2 * divisorsPow128Const * q32 (Z₀ : ℝ)) * Real.sqrt (k : ℝ) * (1 + Real.log (u : ℝ)) := by
        dsimp [B_max]
        have h1 : (M_mod.divisors.card : ℝ) * Real.sqrt (k : ℝ) ≤
            (2 * divisorsPow128Const * q32 (Z₀ : ℝ)) * Real.sqrt (k : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_M (Real.sqrt_nonneg _)
        have hnn_k : 0 ≤ 1 + Real.log (k : ℝ) := by
          have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
          linarith
        exact mul_le_mul h1 hlog_ku hnn_k
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
            (le_trans zero_le_one divisorsPow128Const_ge_one)) (q32_nonneg _))
            (Real.sqrt_nonneg _))
      calc ((1 : ℝ) / Real.sqrt ((g₁ * z₂.natAbs : ℕ) : ℝ)) *
            |(∑ n ∈ Finset.Icc N₁ N₂, f_n n / Real.sqrt (n : ℝ))|
          ≤ ((1 : ℝ) / Real.sqrt ((g₁ * z₂.natAbs : ℕ) : ℝ)) * (B_max / Real.sqrt (N₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left habel (div_nonneg zero_le_one hsgz_pos.le)
        _ = B_max / (Real.sqrt ((g₁ * z₂.natAbs : ℕ) : ℝ) * Real.sqrt (N₁ : ℝ)) := by ring
        _ ≤ ((2 * divisorsPow128Const * q32 (Z₀ : ℝ)) * Real.sqrt (k : ℝ) * (1 + Real.log (u : ℝ))) /
              Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) :=
            div_le_div₀
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (le_trans zero_le_one divisorsPow128Const_ge_one)) (q32_nonneg _))
                (Real.sqrt_nonneg _))
                (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hu_pos))))
              hB_le hsZZ_pos hZ_denom
    · have hzero : ∀ n ∈ N_cop,
          (chiZ ((ε * ((g₁ : ℤ) * (n : ℤ))) * z₂) u : ℝ) /
            Real.sqrt ((((ε * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs : ℝ)) = 0 := by
        intro n _
        have hnatAbs : (((ε * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs) = (g₁ * z₂.natAbs) * n := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, hε_abs, one_mul,
            Int.natAbs_natCast, Int.natAbs_natCast]
          ring
        have hncop : ¬ Nat.Coprime (((ε * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs) u_sq := by
          rw [hnatAbs]
          exact fun h => hcop_gu (h.coprime_dvd_left (dvd_mul_right _ n))
        rw [chiZ_eq_jacobiSym_of_odd _ hu_odd, ← hu_eq,
          jacobiSym_sq_mul_right _ hs_pos (by omega)]
        simp only [hncop, ↓reduceIte]; simp
      rw [Finset.sum_eq_zero hzero, abs_zero]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (le_trans zero_le_one divisorsPow128Const_ge_one)) (q32_nonneg _))
          (Real.sqrt_nonneg _))
          (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hu_pos))))
        hsZZ_pos.le
  have hbij_pos :
      (∑ z₁ ∈ Z₁_pos, (chiZ (z₁ * z₂) u : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ))) =
      ∑ n ∈ N_cop,
        (chiZ (((1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂) u : ℝ) /
          Real.sqrt (((((1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs : ℝ)) := by
    symm
    refine Finset.sum_bij (fun n _ => (g₁ : ℤ) * (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hlo, hhi1, hhi2, hcop_gn, hgcd_gn⟩ := (hmem_Ncop_iff n).mp hn
      have hgn_pos : 1 ≤ g₁ * n := hZ₁.trans hlo
      have hgn_Z0 : g₁ * n ≤ 2 * Z₀ := hhi2.trans hz₂_hi.le
      have hgn_abs : ((g₁ : ℤ) * (n : ℤ)).natAbs = g₁ * n := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      have hgn_cast : ((g₁ * n : ℕ) : ℤ) = (g₁ : ℤ) * (n : ℤ) := Nat.cast_mul g₁ n
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        ?_, ?_, ?_, ?_, ?_⟩, by rw [← hgn_cast]; exact_mod_cast hgn_pos⟩
      · rw [← hgn_cast]; omega
      · rw [← hgn_cast]; exact_mod_cast hgn_Z0
      · change Nat.gcd ((g₁ : ℤ) * (n : ℤ)).natAbs z₂.natAbs = 1
        rw [hgn_abs]; exact hcop_gn
      · rw [hgn_abs]; exact hlo
      · rw [hgn_abs]; exact hhi1
      · rw [hgn_abs]; exact hhi2
      · rw [hgn_abs]; exact hgcd_gn
    · intro n₁ _ n₂ _ heq
      have h1 : g₁ * n₁ = g₁ * n₂ := by
        have : ((g₁ * n₁ : ℕ) : ℤ) = ((g₁ * n₂ : ℕ) : ℤ) := by push_cast; exact heq
        exact_mod_cast this
      exact Nat.eq_of_mul_eq_mul_left hg₁_pos h1
    · intro z₁ hz₁
      obtain ⟨hz_g, hz_pos⟩ := Finset.mem_filter.mp hz₁
      obtain ⟨_, hcop_z, hlo, hhi1, hhi2, hgcd_z⟩ := Finset.mem_filter.mp hz_g
      have hdvd : g₁ ∣ z₁.natAbs := hgcd_z ▸ Nat.gcd_dvd_right b₁ z₁.natAbs
      set n := z₁.natAbs / g₁
      have hgn : g₁ * n = z₁.natAbs := Nat.mul_div_cancel' hdvd
      have hz_eq : (g₁ : ℤ) * (n : ℤ) = z₁ := by
        rw [← Nat.cast_mul, hgn]; exact Int.natAbs_of_nonneg hz_pos.le
      refine ⟨n, (hmem_Ncop_iff n).mpr ⟨hgn.symm ▸ hlo, hgn.symm ▸ hhi1, hgn.symm ▸ hhi2,
        hgn.symm ▸ hcop_z, hgn.symm ▸ hgcd_z⟩, hz_eq⟩
    · intro n _; simp
  have hbij_neg :
      (∑ z₁ ∈ Z₁_neg, (chiZ (z₁ * z₂) u : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ))) =
      ∑ n ∈ N_cop,
        (chiZ (((-1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂) u : ℝ) /
          Real.sqrt (((((-1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs : ℝ)) := by
    symm
    refine Finset.sum_bij (fun n _ => -((g₁ : ℤ) * (n : ℤ))) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hlo, hhi1, hhi2, hcop_gn, hgcd_gn⟩ := (hmem_Ncop_iff n).mp hn
      have hgn_pos : 1 ≤ g₁ * n := hZ₁.trans hlo
      have hgn_Z0 : g₁ * n ≤ 2 * Z₀ := hhi2.trans hz₂_hi.le
      have hgn_abs : (-((g₁ : ℤ) * (n : ℤ))).natAbs = g₁ * n := by
        rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      have hgn_cast : ((g₁ * n : ℕ) : ℤ) = (g₁ : ℤ) * (n : ℤ) := Nat.cast_mul g₁ n
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        ?_, ?_, ?_, ?_, ?_⟩, by rw [← hgn_cast]; omega⟩
      · rw [← hgn_cast]; omega
      · rw [← hgn_cast]; omega
      · change Nat.gcd (-((g₁ : ℤ) * (n : ℤ))).natAbs z₂.natAbs = 1
        rw [hgn_abs]; exact hcop_gn
      · rw [hgn_abs]; exact hlo
      · rw [hgn_abs]; exact hhi1
      · rw [hgn_abs]; exact hhi2
      · rw [hgn_abs]; exact hgcd_gn
    · intro n₁ _ n₂ _ heq
      have h1 : g₁ * n₁ = g₁ * n₂ := by
        have : ((g₁ * n₁ : ℕ) : ℤ) = ((g₁ * n₂ : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      exact Nat.eq_of_mul_eq_mul_left hg₁_pos h1
    · intro z₁ hz₁
      obtain ⟨hz_g, hz_neg⟩ := Finset.mem_filter.mp hz₁
      obtain ⟨_, hcop_z, hlo, hhi1, hhi2, hgcd_z⟩ := Finset.mem_filter.mp hz_g
      have hdvd : g₁ ∣ z₁.natAbs := hgcd_z ▸ Nat.gcd_dvd_right b₁ z₁.natAbs
      set n := z₁.natAbs / g₁
      have hgn : g₁ * n = z₁.natAbs := Nat.mul_div_cancel' hdvd
      have hz_eq : -((g₁ : ℤ) * (n : ℤ)) = z₁ := by
        rw [← Nat.cast_mul, hgn]
        rcases Int.natAbs_eq z₁ with h | h <;> omega
      refine ⟨n, (hmem_Ncop_iff n).mpr ⟨hgn.symm ▸ hlo, hgn.symm ▸ hhi1, hgn.symm ▸ hhi2,
        hgn.symm ▸ hcop_z, hgn.symm ▸ hgcd_z⟩, hz_eq⟩
    · intro n _; simp
  rw [hsplit_sign, Finset.sum_union hdisj_sign, hbij_pos, hbij_neg]
  calc |(∑ n ∈ N_cop,
          (chiZ (((1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂) u : ℝ) /
            Real.sqrt (((((1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs : ℝ))) +
        (∑ n ∈ N_cop,
          (chiZ (((-1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂) u : ℝ) /
            Real.sqrt (((((-1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs : ℝ)))|
      ≤ |(∑ n ∈ N_cop,
          (chiZ (((1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂) u : ℝ) /
            Real.sqrt (((((1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs : ℝ)))| +
        |(∑ n ∈ N_cop,
          (chiZ (((-1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂) u : ℝ) /
            Real.sqrt (((((-1 : ℤ) * ((g₁ : ℤ) * (n : ℤ))) * z₂).natAbs : ℝ)))| := abs_add_le _ _
    _ ≤ ((2 * divisorsPow128Const * q32 (Z₀ : ℝ)) * Real.sqrt (k : ℝ) * (1 + Real.log (u : ℝ)) /
          Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) +
        ((2 * divisorsPow128Const * q32 (Z₀ : ℝ)) * Real.sqrt (k : ℝ) * (1 + Real.log (u : ℝ)) /
          Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) :=
        add_le_add (hsign_bound 1 (Or.inl rfl)) (hsign_bound (-1) (Or.inr rfl))
    _ = (4 * divisorsPow128Const * q32 (Z₀ : ℝ)) *
          Real.sqrt (k : ℝ) * (1 + Real.log (u : ℝ)) /
            Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) := by ring

private def divisorsPow64Const : ℝ :=
  (exists_divisors_pow_le_real 64 (by omega)).choose

private lemma divisorsPow64Const_ge_one : 1 ≤ divisorsPow64Const :=
  (exists_divisors_pow_le_real 64 (by omega)).choose_spec.1

private lemma sum_b_divisors_sq_div_sqrt_le {L : ℝ} (hL : 32 ≤ L) {R_b : ℕ}
    (hRb : R_b ≤ Nat.floor (L ^ 45)) :
    (∑ b ∈ Finset.Icc (1 : ℕ) R_b, ((b.divisors.card : ℝ) ^ 2) / Real.sqrt (b : ℝ)) ≤
      2 * divisorsPow64Const * L ^ 25 := by
  have hL_pos : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hRb_r : (R_b : ℝ) ≤ L ^ 46 := by
    have h1 : (R_b : ℝ) ≤ (Nat.floor (L ^ 45) : ℝ) := by exact_mod_cast hRb
    have h2 : (Nat.floor (L ^ 45) : ℝ) ≤ L ^ 45 := Nat.floor_le (by positivity)
    have h3 : L ^ 45 ≤ L ^ 46 := pow_le_pow_right₀ hL1 (by omega)
    linarith
  have hpt : ∀ b ∈ Finset.Icc (1 : ℕ) R_b, ((b.divisors.card : ℝ) ^ 2) ≤ divisorsPow64Const * L ^ 2 := by
    intro b hb
    obtain ⟨hb1, hbR⟩ := Finset.mem_Icc.mp hb
    have hb_r : (b : ℝ) ≤ L ^ 64 := by
      have h1 : (b : ℝ) ≤ (R_b : ℝ) := by exact_mod_cast hbR
      exact (h1.trans hRb_r).trans (pow_le_pow_right₀ hL1 (by omega))
    have h64 := (exists_divisors_pow_le_real 64 (by omega)).choose_spec.2 b hb1
    change (b.divisors.card : ℝ) ^ 64 ≤ divisorsPow64Const * (b : ℝ) at h64
    have hpow32 : (((b.divisors.card : ℝ) ^ 2)) ^ 32 ≤ (divisorsPow64Const * L ^ 2) ^ 32 := by
      calc (((b.divisors.card : ℝ) ^ 2)) ^ 32 = (b.divisors.card : ℝ) ^ 64 := by ring
        _ ≤ divisorsPow64Const * (b : ℝ) := h64
        _ ≤ divisorsPow64Const * L ^ 64 :=
            mul_le_mul_of_nonneg_left hb_r (le_trans zero_le_one divisorsPow64Const_ge_one)
        _ ≤ divisorsPow64Const ^ 32 * (L ^ 2) ^ 32 := by
            have : L ^ 64 = (L ^ 2) ^ 32 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right
              (le_self_pow₀ divisorsPow64Const_ge_one (by omega)) (by positivity)
        _ = (divisorsPow64Const * L ^ 2) ^ 32 := by ring
    exact le_of_pow_le_pow_left₀ (by omega : 32 ≠ 0)
      (mul_nonneg (le_trans zero_le_one divisorsPow64Const_ge_one) (sq_nonneg L)) hpow32
  have hsqrt_Rb : Real.sqrt (R_b : ℝ) ≤ L ^ 23 := by
    calc Real.sqrt (R_b : ℝ) ≤ Real.sqrt (L ^ 46) := Real.sqrt_le_sqrt hRb_r
      _ = Real.sqrt ((L ^ 23) ^ 2) := by congr 1; ring
      _ = L ^ 23 := Real.sqrt_sq (by positivity)
  calc (∑ b ∈ Finset.Icc (1 : ℕ) R_b, ((b.divisors.card : ℝ) ^ 2) / Real.sqrt (b : ℝ))
      ≤ ∑ b ∈ Finset.Icc (1 : ℕ) R_b,
          (divisorsPow64Const * L ^ 2) * ((1 : ℝ) / Real.sqrt (b : ℝ)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        calc ((b.divisors.card : ℝ) ^ 2) / Real.sqrt (b : ℝ)
            ≤ (divisorsPow64Const * L ^ 2) / Real.sqrt (b : ℝ) :=
              div_le_div_of_nonneg_right (hpt b hb) (Real.sqrt_nonneg _)
          _ = (divisorsPow64Const * L ^ 2) * ((1 : ℝ) / Real.sqrt (b : ℝ)) := by ring
    _ = (divisorsPow64Const * L ^ 2) *
          (∑ b ∈ Finset.Icc (1 : ℕ) R_b, (1 : ℝ) / Real.sqrt (b : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (divisorsPow64Const * L ^ 2) * (2 * Real.sqrt (R_b : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le R_b)
          (mul_nonneg (le_trans zero_le_one divisorsPow64Const_ge_one) (sq_nonneg L))
    _ ≤ (divisorsPow64Const * L ^ 2) * (2 * L ^ 23) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_Rb (by norm_num))
          (mul_nonneg (le_trans zero_le_one divisorsPow64Const_ge_one) (sq_nonneg L))
    _ = 2 * divisorsPow64Const * L ^ 25 := by ring

private def pieceDShellConst : ℝ :=
  3840 * divisorsPow128Const * divisorsPow64Const

private lemma pieceDShellConst_pos : 0 < pieceDShellConst := by
  unfold pieceDShellConst
  have h1 := divisorsPow128Const_ge_one
  have h2 := divisorsPow64Const_ge_one
  positivity

private lemma pieceD_shell_le {B : ℝ} (hB_large : Real.exp 32 ≤ B)
    {Z₁ Z₀ D₀ : ℕ} (hZ₁ : 1 ≤ Z₁) (hZ₁_hi : Z₁ ≤ 2 * Z₀) (hZ₀ : 1 ≤ Z₀)
    (hZ₀_B : (Z₀ : ℝ) ≤ 2 * B) (hZ_large : 16 * (Real.log B) ^ 160 ≤ (Z₀ : ℝ))
    (hD₀ : 1 ≤ D₀) :
    let L := Real.log B
    let R_b := min (Nat.floor (L ^ 45)) (2 * D₀)
    let U_cut := Nat.floor (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10) + 1
    let Z_sh := (zHalfSet Z₀).filter (fun z => Z₁ ≤ z.1.natAbs ∧ z.1.natAbs < 2 * Z₁)
    |(∑ z ∈ Z_sh,
        ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
          (∑ b ∈ (Finset.Icc (1 : ℕ) R_b).filter
              (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
            wBad (z.1 * z.2).natAbs b *
              (∑ u ∈ (Finset.Icc (1 : ℕ) (min U_cut ((2 * D₀ - 1) / b))).filter
                  (fun u => Odd u ∧ ¬ IsSquare u),
                (chiZ (z.1 * z.2) u : ℝ) *
                  (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)))))| ≤
      64 * L ^ 91 + pieceDShellConst * (Z₀ : ℝ) / L ^ 4 := by
  intro L R_b U_cut Z_sh
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have hL_pos : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hB_ge_64 : (64 : ℝ) ≤ B := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
    have hexp : (Real.exp 1) ^ 32 = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (64 : ℝ) ≤ (2 : ℝ) ^ 32 by norm_num]
  have hU_pos : 1 ≤ U_cut := by dsimp [U_cut]; omega
  have hsZZ_ge1 : (1 : ℝ) ≤ Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_pos hZ₁ hZ₀)
  have hU_le_sqrt : (U_cut : ℝ) ≤ 4 * Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10 := by
    have hfl : (Nat.floor (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10) : ℝ) ≤
        Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10 := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10 :=
      one_le_mul_of_one_le_of_one_le hsZZ_ge1 (one_le_pow₀ hL1)
    have hcast : (U_cut : ℝ) =
        (Nat.floor (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10) : ℝ) + 1 := by
      dsimp [U_cut]; push_cast; rfl
    rw [hcast]; linarith
  have hU_le_4Zsq : (U_cut : ℝ) ≤ 4 * (Z₀ : ℝ) ^ 2 := by
    have hsZZ_le : Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) ≤ 2 * (Z₀ : ℝ) := by
      have h1 : ((Z₁ * Z₀ : ℕ) : ℝ) ≤ (2 * (Z₀ : ℝ)) ^ 2 := by
        have : Z₁ * Z₀ ≤ (2 * Z₀) ^ 2 := by nlinarith
        exact_mod_cast this
      exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
    have hL10_Z : 2 * L ^ 10 ≤ (Z₀ : ℝ) := by
      have : L ^ 10 ≤ L ^ 160 := pow_le_pow_right₀ hL1 (by omega)
      linarith
    calc (U_cut : ℝ) ≤ 4 * Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10 := hU_le_sqrt
      _ ≤ 4 * (2 * (Z₀ : ℝ)) * L ^ 10 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsZZ_le (by norm_num)) (by positivity)
      _ = 4 * (Z₀ : ℝ) * (2 * L ^ 10) := by ring
      _ ≤ 4 * (Z₀ : ℝ) * (Z₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hL10_Z (by positivity)
      _ = 4 * (Z₀ : ℝ) ^ 2 := by ring
  have hlogU : 1 + Real.log (U_cut : ℝ) ≤ 4 * L := by
    have hUB3 : (U_cut : ℝ) ≤ B ^ 3 := by
      calc (U_cut : ℝ) ≤ 4 * (Z₀ : ℝ) ^ 2 := hU_le_4Zsq
        _ ≤ 4 * (2 * B) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Z₀) hZ₀_B 2) (by norm_num)
        _ = 16 * B ^ 2 := by ring
        _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right (by linarith : (16 : ℝ) ≤ B) (sq_nonneg B)
        _ = B ^ 3 := by ring
    have h1 : Real.log (U_cut : ℝ) ≤ 3 * L := by
      calc Real.log (U_cut : ℝ)
          ≤ Real.log (B ^ 3) := Real.log_le_log (by exact_mod_cast hU_pos) hUB3
        _ = 3 * L := by dsimp [L]; rw [Real.log_pow]; norm_num
    linarith
  let uSum (zz : ℤ) (b : ℕ) : ℝ :=
    ∑ u ∈ (Finset.Icc (1 : ℕ) (min U_cut ((2 * D₀ - 1) / b))).filter
        (fun u => Odd u ∧ ¬ IsSquare u),
      (chiZ zz u : ℝ) * (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ))
  let fD (z : ℤ × ℤ) : ℝ :=
    ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
      (∑ b ∈ (Finset.Icc (1 : ℕ) R_b).filter
          (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
        wBad (z.1 * z.2).natAbs b * uSum (z.1 * z.2) b)
  let Z_rel := zRelSet Z₁ Z₀
  let Z_sq := Z_rel.filter (fun z => IsSquare (z.1 * z.2))
  have hrel_split : Z_rel = Z_sh ∪ Z_sq := by
    ext z
    simp only [Z_rel, Z_sh, Z_sq, zRelSet, zHalfSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hbox, hcop, h1lo, h1hi, hle, h2lo, h2hi⟩
      have hz1 : z.1 ≠ 0 := fun h0 => by simp [h0] at h1lo; omega
      have hz2 : z.2 ≠ 0 := fun h0 => by simp [h0] at h2lo; omega
      by_cases hsq : IsSquare (z.1 * z.2)
      · exact Or.inr ⟨⟨hbox, hcop, h1lo, h1hi, hle, h2lo, h2hi⟩, hsq⟩
      · exact Or.inl ⟨⟨hbox, hcop, hz1, hz2, hsq, hle, h2lo, h2hi⟩, h1lo, h1hi⟩
    · rintro (⟨⟨hbox, hcop, _, _, _, hle, h2lo, h2hi⟩, h1lo, h1hi⟩ | ⟨h, _⟩)
      · exact ⟨hbox, hcop, h1lo, h1hi, hle, h2lo, h2hi⟩
      · exact h
  have hrel_disj : Disjoint Z_sh Z_sq := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.2.2.1 (Finset.mem_filter.mp h2).2
  have hsq_err : (∑ z ∈ Z_sq, |fD z|) ≤ 64 * L ^ 91 := by
    have hRb_L45 : (R_b : ℝ) ≤ L ^ 45 := by
      have h1 : R_b ≤ Nat.floor (L ^ 45) := min_le_left _ _
      exact (show (R_b : ℝ) ≤ (Nat.floor (L ^ 45) : ℝ) by exact_mod_cast h1).trans
        (Nat.floor_le (by positivity))
    have hpt_sq : ∀ z ∈ Z_sq, |fD z| ≤
        ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) * (8 * L ^ 91) := by
      intro z _
      dsimp [fD]
      rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (Real.sqrt_nonneg _))
      have hb_pt : ∀ b ∈ (Finset.Icc (1 : ℕ) R_b).filter
          (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
          |wBad (z.1 * z.2).natAbs b * uSum (z.1 * z.2) b| ≤ L ^ 45 * (8 * L) := by
        intro b hb
        obtain ⟨hb_icc, _⟩ := Finset.mem_filter.mp hb
        obtain ⟨hb1, hbR⟩ := Finset.mem_Icc.mp hb_icc
        have hbr_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
        have hw_le : wBad (z.1 * z.2).natAbs b ≤ L ^ 45 := by
          unfold wBad
          have hd_le : (b.divisors.card : ℝ) ≤ (b : ℝ) := by
            have hsub : b.divisors ⊆ Finset.Icc 1 b := fun d hd =>
              Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hb1 (Nat.mem_divisors.mp hd).1⟩
            have hc : b.divisors.card ≤ b := (Finset.card_le_card hsub).trans (by simp)
            exact_mod_cast hc
          have hgcd_le : Real.sqrt (Nat.gcd b (z.1 * z.2).natAbs : ℝ) ≤ (b : ℝ) := by
            have h1 : Nat.gcd b (z.1 * z.2).natAbs ≤ b := Nat.le_of_dvd hb1 (Nat.gcd_dvd_left _ _)
            have h2 : (Nat.gcd b (z.1 * z.2).natAbs : ℝ) ≤ (b : ℝ) ^ 2 := by
              have hc : (Nat.gcd b (z.1 * z.2).natAbs : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
              have hb1_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
              nlinarith
            exact (Real.sqrt_le_sqrt h2).trans (by rw [Real.sqrt_sq hbr_pos.le])
          calc ((b.divisors.card : ℝ) * Real.sqrt (Nat.gcd b (z.1 * z.2).natAbs : ℝ)) / (b : ℝ)
              ≤ ((b : ℝ) * (b : ℝ)) / (b : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul hd_le hgcd_le (Real.sqrt_nonneg _) hbr_pos.le) hbr_pos.le
            _ = (b : ℝ) := mul_div_cancel_right₀ (b : ℝ) hbr_pos.ne'
            _ ≤ (R_b : ℝ) := by exact_mod_cast hbR
            _ ≤ L ^ 45 := hRb_L45
        have hG₁_pos : 1 ≤ (D₀ + b - 1) / b := Nat.div_pos (by omega) hb1
        have hG₂_le : (2 * D₀ - 1) / b ≤ 2 * ((D₀ + b - 1) / b) := by
          have hlt : D₀ + b - 1 < ((D₀ + b - 1) / b) * b + b := Nat.lt_div_mul_add hb1
          have h1 : D₀ ≤ ((D₀ + b - 1) / b) * b := by omega
          refine Nat.div_le_of_le_mul ?_
          calc 2 * D₀ - 1 ≤ 2 * D₀ := Nat.sub_le _ _
            _ ≤ 2 * (((D₀ + b - 1) / b) * b) := Nat.mul_le_mul_left 2 h1
            _ = b * (2 * ((D₀ + b - 1) / b)) := by ring
        have hu_le_8L : |uSum (z.1 * z.2) b| ≤ 8 * L := by
          dsimp [uSum]
          calc |(∑ u ∈ (Finset.Icc (1 : ℕ) (min U_cut ((2 * D₀ - 1) / b))).filter
                  (fun u => Odd u ∧ ¬ IsSquare u),
                (chiZ (z.1 * z.2) u : ℝ) *
                  (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)))|
              ≤ ∑ u ∈ (Finset.Icc (1 : ℕ) (min U_cut ((2 * D₀ - 1) / b))).filter
                  (fun u => Odd u ∧ ¬ IsSquare u),
                |(chiZ (z.1 * z.2) u : ℝ) *
                  (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ u ∈ Finset.Icc (1 : ℕ) U_cut, 2 * ((1 : ℝ) / (u : ℝ)) := by
                calc _ ≤ ∑ u ∈ (Finset.Icc (1 : ℕ) (min U_cut ((2 * D₀ - 1) / b))).filter
                      (fun u => Odd u ∧ ¬ IsSquare u), 2 * ((1 : ℝ) / (u : ℝ)) := by
                      refine Finset.sum_le_sum fun u hu => ?_
                      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
                      obtain ⟨hw_nn, hw2⟩ := wHar_nonneg_and_le_two hG₁_pos hG₂_le hu1
                      have habs_u : |(u : ℝ)| = (u : ℝ) := abs_of_nonneg (Nat.cast_nonneg u)
                      rw [abs_mul, abs_div, abs_of_nonneg hw_nn, habs_u]
                      calc |(chiZ (z.1 * z.2) u : ℝ)| *
                            (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ))
                          ≤ 1 * (2 / (u : ℝ)) :=
                            mul_le_mul (abs_chiZ_le_one _ u)
                              (div_le_div_of_nonneg_right hw2 (Nat.cast_nonneg u))
                              (div_nonneg hw_nn (Nat.cast_nonneg u)) zero_le_one
                        _ = 2 * ((1 : ℝ) / (u : ℝ)) := by ring
                  _ ≤ ∑ u ∈ Finset.Icc (1 : ℕ) U_cut, 2 * ((1 : ℝ) / (u : ℝ)) :=
                      Finset.sum_le_sum_of_subset_of_nonneg
                        (fun u hu => Finset.mem_Icc.mpr
                          ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1,
                           ((Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2).trans (min_le_left _ _)⟩)
                        (fun _ _ _ => mul_nonneg (by norm_num) (div_nonneg zero_le_one (Nat.cast_nonneg _)))
            _ = 2 * (∑ u ∈ Finset.Icc (1 : ℕ) U_cut, (1 : ℝ) / (u : ℝ)) := by
                rw [← Finset.mul_sum]
            _ ≤ 2 * (1 + Real.log (U_cut : ℝ)) :=
                mul_le_mul_of_nonneg_left (harmonic_Icc_le_one_add_log hU_pos) (by norm_num)
            _ ≤ 2 * (4 * L) := mul_le_mul_of_nonneg_left hlogU (by norm_num)
            _ = 8 * L := by ring
        rw [abs_mul, abs_of_nonneg (wBad_nonneg _ _)]
        exact mul_le_mul hw_le hu_le_8L (abs_nonneg _) (by positivity)
      calc |(∑ b ∈ (Finset.Icc (1 : ℕ) R_b).filter
              (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
            wBad (z.1 * z.2).natAbs b * uSum (z.1 * z.2) b)|
          ≤ ∑ b ∈ (Finset.Icc (1 : ℕ) R_b).filter
              (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
            |wBad (z.1 * z.2).natAbs b * uSum (z.1 * z.2) b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ (Finset.Icc (1 : ℕ) R_b).filter
              (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
            (L ^ 45 * (8 * L)) := Finset.sum_le_sum hb_pt
        _ ≤ ∑ _b ∈ Finset.Icc (1 : ℕ) R_b, (L ^ 45 * (8 * L)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = (R_b : ℝ) * (L ^ 45 * (8 * L)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
        _ ≤ L ^ 45 * (L ^ 45 * (8 * L)) :=
            mul_le_mul_of_nonneg_right hRb_L45 (by positivity)
        _ = 8 * L ^ 91 := by ring
    calc (∑ z ∈ Z_sq, |fD z|)
        ≤ ∑ z ∈ Z_sq, ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) * (8 * L ^ 91) :=
          Finset.sum_le_sum hpt_sq
      _ = (∑ z ∈ Z_sq, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) * (8 * L ^ 91) := by
          rw [← Finset.sum_mul]
      _ ≤ 8 * (8 * L ^ 91) :=
          mul_le_mul_of_nonneg_right (sum_inv_sqrt_zRel_isSquare_le hZ₁ hZ₀) (by positivity)
      _ = 64 * L ^ 91 := by ring
  -- Main cancellation on `Z_rel`
  let Z₂_set := (Finset.Icc (-(2 * Z₀ : ℤ)) (2 * Z₀ : ℤ)).filter
    (fun z₂ => Z₀ ≤ z₂.natAbs ∧ z₂.natAbs < 2 * Z₀)
  let Z₁_fib (z₂ : ℤ) := (Finset.Icc (-(2 * Z₀ : ℤ)) (2 * Z₀ : ℤ)).filter
    (fun z₁ => Int.gcd z₁ z₂ = 1 ∧ Z₁ ≤ z₁.natAbs ∧ z₁.natAbs < 2 * Z₁ ∧ z₁.natAbs ≤ z₂.natAbs)
  have hrel_prod :
      (∑ z ∈ Z_rel, fD z) =
        ∑ z₂ ∈ Z₂_set, ∑ b ∈ Finset.Icc (1 : ℕ) R_b,
          ∑ z₁ ∈ Z₁_fib z₂,
            if b.primeFactors ⊆ (2 * ((z₁ * z₂).natAbs)).primeFactors then
              wBad (z₁ * z₂).natAbs b * uSum (z₁ * z₂) b *
                ((1 : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))
            else 0 := by
    have hmaps : ∀ z ∈ Z_rel, z.2 ∈ Z₂_set := by
      intro z hz
      obtain ⟨hbox, _, _, _, _, h2lo, h2hi⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hbox).2, h2lo, h2hi⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun z₂ hz₂ => ?_
    obtain ⟨hz₂_icc, hz₂_lo, hz₂_hi⟩ := Finset.mem_filter.mp hz₂
    have hfib_eq :
        (∑ z ∈ Z_rel.filter (fun z => z.2 = z₂), fD z) =
          ∑ z₁ ∈ Z₁_fib z₂, fD (z₁, z₂) := by
      symm
      refine Finset.sum_bij (fun z₁ _ => (z₁, z₂)) ?_ ?_ ?_ ?_
      · intro z₁ hz₁
        obtain ⟨hz₁_icc, hcop, h1lo, h1hi, hle⟩ := Finset.mem_filter.mp hz₁
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hz₁_icc, hz₂_icc⟩, hcop, h1lo, h1hi, hle, hz₂_lo, hz₂_hi⟩, rfl⟩
      · intro a _ b _ h; exact (Prod.mk.inj h).1
      · intro ⟨z₁, z₂'⟩ hz
        obtain ⟨hz_rel, h2eq⟩ := Finset.mem_filter.mp hz
        dsimp only at h2eq; subst z₂'
        obtain ⟨hbox, hcop, h1lo, h1hi, hle, _, _⟩ := Finset.mem_filter.mp hz_rel
        exact ⟨z₁, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hbox).1, hcop, h1lo, h1hi, hle⟩, rfl⟩
      · intro _ _; rfl
    rw [hfib_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    dsimp [fD]
    rw [sum_filter_real (Finset.Icc (1 : ℕ) R_b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  have hrel_bound : |(∑ z ∈ Z_rel, fD z)| ≤ pieceDShellConst * (Z₀ : ℝ) / L ^ 4 := by
    rw [hrel_prod]
    have hL5_q32 : L ^ 5 ≤ q32 (Z₀ : ℝ) := by
      have hpow : (L ^ 5) ^ 32 ≤ (q32 (Z₀ : ℝ)) ^ 32 := by
        rw [q32_pow_32 (Nat.cast_nonneg Z₀)]
        linarith [show (L ^ 5) ^ 32 = L ^ 160 by ring, show (0 : ℝ) ≤ L ^ 160 by positivity]
      exact le_of_pow_le_pow_left₀ (by omega : 32 ≠ 0) (q32_nonneg _) hpow
    have hL35_q7 : L ^ 35 ≤ (q32 (Z₀ : ℝ)) ^ 7 := by
      calc L ^ 35 = (L ^ 5) ^ 7 := by ring
        _ ≤ (q32 (Z₀ : ℝ)) ^ 7 := pow_le_pow_left₀ (by positivity) hL5_q32 7
    have hq32_pos : 0 < q32 (Z₀ : ℝ) := lt_of_lt_of_le (pow_pos hL_pos 5) hL5_q32
    have hsqrt_U : Real.sqrt (U_cut : ℝ) ≤
        2 * Real.sqrt (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) * L ^ 5 := by
      have h1 : 4 * Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10 =
          (2 * Real.sqrt (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) * L ^ 5) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
      calc Real.sqrt (U_cut : ℝ)
          ≤ Real.sqrt (4 * Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10) := Real.sqrt_le_sqrt hU_le_sqrt
        _ = 2 * Real.sqrt (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) * L ^ 5 := by
            rw [h1, Real.sqrt_sq (by positivity)]
    have hz₂_b_bound : ∀ z₂ ∈ Z₂_set, ∀ b ∈ Finset.Icc (1 : ℕ) R_b,
        |(∑ z₁ ∈ Z₁_fib z₂,
            if b.primeFactors ⊆ (2 * ((z₁ * z₂).natAbs)).primeFactors then
              wBad (z₁ * z₂).natAbs b * uSum (z₁ * z₂) b *
                ((1 : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))
            else 0)| ≤
          (((b.divisors.card : ℝ) ^ 2) / Real.sqrt (b : ℝ)) *
            (384 * divisorsPow128Const * L ^ 6 / L ^ 35) := by
      intro z₂ hz₂ b hb
      obtain ⟨_, hz₂_lo, hz₂_hi⟩ := Finset.mem_filter.mp hz₂
      obtain ⟨hb1, hbR⟩ := Finset.mem_Icc.mp hb
      have hz₂_pos : 1 ≤ z₂.natAbs := hZ₀.trans hz₂_lo
      set b₁ := eGood z₂.natAbs b
      have hb₁_pos : 1 ≤ b₁ := eGood_pos z₂.natAbs b
      have hb₁_dvd_b : b₁ ∣ b := ⟨eBad z₂.natAbs b, by rw [mul_comm, eBad_mul_eGood hb1]⟩
      have hb₁_le_b : b₁ ≤ b := Nat.le_of_dvd hb1 hb₁_dvd_b
      have hb_le_Z₀ : b ≤ Z₀ := by
        have h1 : (b : ℝ) ≤ L ^ 45 := by
          have hb_fl : b ≤ Nat.floor (L ^ 45) := hbR.trans (min_le_left _ _)
          exact (show (b : ℝ) ≤ (Nat.floor (L ^ 45) : ℝ) by exact_mod_cast hb_fl).trans
            (Nat.floor_le (by positivity))
        have h2 : L ^ 45 ≤ (Z₀ : ℝ) := by
          have : L ^ 45 ≤ L ^ 160 := pow_le_pow_right₀ hL1 (by omega)
          linarith
        exact_mod_cast (h1.trans h2)
      have hb₁_le_Z₀ : b₁ ≤ Z₀ := hb₁_le_b.trans hb_le_Z₀
      have hcop_b1 : Nat.Coprime b₁ z₂.natAbs := coprime_eGood z₂.natAbs b
      have hmaps_g : ∀ z₁ ∈ Z₁_fib z₂, Nat.gcd b₁ z₁.natAbs ∈ b₁.divisors := fun z₁ _ =>
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_g]
      have hg₁_bound : ∀ g₁ ∈ b₁.divisors,
          |(∑ z₁ ∈ (Z₁_fib z₂).filter (fun z₁ => Nat.gcd b₁ z₁.natAbs = g₁),
              if b.primeFactors ⊆ (2 * ((z₁ * z₂).natAbs)).primeFactors then
                wBad (z₁ * z₂).natAbs b * uSum (z₁ * z₂) b *
                  ((1 : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))
              else 0)| ≤
            ((b.divisors.card : ℝ) / Real.sqrt (b : ℝ)) *
              (384 * divisorsPow128Const * L ^ 6 / L ^ 35) := by
        intro g₁ hg₁
        have hg₁_div : g₁ ∣ b₁ := (Nat.mem_divisors.mp hg₁).1
        let Z₁_g := (Z₁_fib z₂).filter (fun z₁ => Nat.gcd b₁ z₁.natAbs = g₁)
        by_cases hpf_g : b₁.primeFactors ⊆ insert 2 g₁.primeFactors
        · let w_const : ℝ :=
            ((b.divisors.card : ℝ) * Real.sqrt ((g₁ * Nat.gcd b z₂.natAbs : ℕ) : ℝ)) / (b : ℝ)
          have hterm_eq : ∀ z₁ ∈ Z₁_g,
              (if b.primeFactors ⊆ (2 * ((z₁ * z₂).natAbs)).primeFactors then
                wBad (z₁ * z₂).natAbs b * uSum (z₁ * z₂) b *
                  ((1 : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))
              else 0) =
              w_const * (uSum (z₁ * z₂) b * ((1 : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))) := by
            intro z₁ hz₁
            obtain ⟨hz₁_f, hgcd_eq⟩ := Finset.mem_filter.mp hz₁
            obtain ⟨_, hcop_z, h1lo, _, _⟩ := Finset.mem_filter.mp hz₁_f
            have hz₁_pos : 1 ≤ z₁.natAbs := hZ₁.trans h1lo
            have hmul_abs : (z₁ * z₂).natAbs = z₁.natAbs * z₂.natAbs := Int.natAbs_mul z₁ z₂
            have hpf_z : b.primeFactors ⊆ (2 * ((z₁ * z₂).natAbs)).primeFactors := by
              rw [hmul_abs, primeFactors_subset_two_mul_iff_eGood hb1 hz₁_pos hz₂_pos]
              change b₁.primeFactors ⊆ insert 2 (Nat.gcd b₁ z₁.natAbs).primeFactors
              rwa [hgcd_eq]
            have hw_eq : wBad (z₁ * z₂).natAbs b = w_const := by
              unfold wBad; dsimp [w_const]
              rw [hmul_abs, gcd_mul_eq_eGood_gcd_mul hb1 hz₂_pos hcop_z, hgcd_eq]
            simp only [hpf_z, ↓reduceIte, hw_eq]; ring
          rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, abs_mul]
          have hw_nn : 0 ≤ w_const :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
          rw [abs_of_nonneg hw_nn]
          by_cases hZ₁g_ne : Z₁_g.Nonempty
          · obtain ⟨z₁₀, hz₁₀⟩ := hZ₁g_ne
            have hw_le_b : w_const ≤ (b.divisors.card : ℝ) / Real.sqrt (b : ℝ) := by
              obtain ⟨hz₁₀_f, hgcd₀⟩ := Finset.mem_filter.mp hz₁₀
              have hcop₀ := (Finset.mem_filter.mp hz₁₀_f).2.1
              have hgcd_le_b : g₁ * Nat.gcd b z₂.natAbs ≤ b := by
                have h := gcd_mul_eq_eGood_gcd_mul hb1 hz₂_pos hcop₀
                change Nat.gcd b (z₁₀.natAbs * z₂.natAbs) = Nat.gcd b₁ z₁₀.natAbs * Nat.gcd b z₂.natAbs at h
                rw [hgcd₀] at h
                rw [← h]
                exact Nat.le_of_dvd hb1 (Nat.gcd_dvd_left _ _)
              have hbr_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
              have hsb_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hbr_pos
              dsimp [w_const]
              calc ((b.divisors.card : ℝ) * Real.sqrt ((g₁ * Nat.gcd b z₂.natAbs : ℕ) : ℝ)) / (b : ℝ)
                  ≤ ((b.divisors.card : ℝ) * Real.sqrt (b : ℝ)) / (b : ℝ) :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hgcd_le_b))
                        (Nat.cast_nonneg _)) hbr_pos.le
                _ = ((b.divisors.card : ℝ) * Real.sqrt (b : ℝ)) / (Real.sqrt (b : ℝ)) ^ 2 := by
                    rw [Real.sq_sqrt hbr_pos.le]
                _ = (b.divisors.card : ℝ) / Real.sqrt (b : ℝ) := by
                    rw [sq, mul_div_mul_right _ _ hsb_pos.ne']
            let U_b := (Finset.Icc (1 : ℕ) (min U_cut ((2 * D₀ - 1) / b))).filter
              (fun u => Odd u ∧ ¬ IsSquare u)
            have hswap_u :
                (∑ z₁ ∈ Z₁_g, uSum (z₁ * z₂) b * ((1 : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))) =
                ∑ u ∈ U_b,
                  (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)) *
                    (∑ z₁ ∈ Z₁_g, (chiZ (z₁ * z₂) u : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ))) := by
              trans (∑ z₁ ∈ Z₁_g, ∑ u ∈ U_b,
                (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)) *
                  ((chiZ (z₁ * z₂) u : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ))))
              · refine Finset.sum_congr rfl fun z₁ _ => ?_
                dsimp [uSum, U_b]; rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ => by ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]
            rw [hswap_u]
            have hG₁_pos : 1 ≤ (D₀ + b - 1) / b := Nat.div_pos (by omega) hb1
            have hG₂_le : (2 * D₀ - 1) / b ≤ 2 * ((D₀ + b - 1) / b) := by
              have hlt : D₀ + b - 1 < ((D₀ + b - 1) / b) * b + b := Nat.lt_div_mul_add hb1
              have h1 : D₀ ≤ ((D₀ + b - 1) / b) * b := by omega
              refine Nat.div_le_of_le_mul ?_
              calc 2 * D₀ - 1 ≤ 2 * D₀ := Nat.sub_le _ _
                _ ≤ 2 * (((D₀ + b - 1) / b) * b) := Nat.mul_le_mul_left 2 h1
                _ = b * (2 * ((D₀ + b - 1) / b)) := by ring
            have hZ₁_g_eq : Z₁_g =
                (Finset.Icc (-(2 * Z₀ : ℤ)) (2 * Z₀ : ℤ)).filter fun z₁ =>
                  Int.gcd z₁ z₂ = 1 ∧ Z₁ ≤ z₁.natAbs ∧ z₁.natAbs < 2 * Z₁ ∧
                    z₁.natAbs ≤ z₂.natAbs ∧ Nat.gcd b₁ z₁.natAbs = g₁ := by
              ext z₁; simp only [Z₁_g, Z₁_fib, Finset.mem_filter]; tauto
            have hu_sum_le :
                |(∑ u ∈ U_b,
                  (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)) *
                    (∑ z₁ ∈ Z₁_g, (chiZ (z₁ * z₂) u : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ))))| ≤
                384 * divisorsPow128Const * L ^ 6 / L ^ 35 := by
              have hu_pt : ∀ u ∈ U_b,
                  |(wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)) *
                    (∑ z₁ ∈ Z₁_g, (chiZ (z₁ * z₂) u : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))| ≤
                  ((16 * divisorsPow128Const * q32 (Z₀ : ℝ) * L) /
                    Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) *
                    ((wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)) *
                      Real.sqrt (sqfPart u : ℝ)) := by
                intro u hu
                obtain ⟨hu_icc, hu_odd, hu_nsq⟩ := Finset.mem_filter.mp hu
                obtain ⟨hu1, hu_min⟩ := Finset.mem_Icc.mp hu_icc
                have hu_U : (u : ℝ) ≤ (U_cut : ℝ) := by
                  exact_mod_cast (hu_min.trans (min_le_left _ _))
                obtain ⟨hw_nn, _⟩ := wHar_nonneg_and_le_two hG₁_pos hG₂_le hu1
                rw [abs_mul, abs_of_nonneg (div_nonneg hw_nn (Nat.cast_nonneg u)), hZ₁_g_eq]
                have hz1_le := abs_sum_z1_fiber_chiZ_div_sqrt_le hZ₁ hZ₀ hz₂_lo hz₂_hi
                  hb₁_pos hb₁_le_Z₀ hcop_b1 hg₁_div hu1 hu_odd hu_nsq (hu_U.trans hU_le_4Zsq)
                have hlogu : 1 + Real.log (u : ℝ) ≤ 4 * L :=
                  (add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hu1) hu_U)).trans hlogU
                have hz1_le' :
                    |(∑ z₁ ∈ (Finset.Icc (-(2 * Z₀ : ℤ)) (2 * Z₀ : ℤ)).filter (fun z₁ =>
                        Int.gcd z₁ z₂ = 1 ∧ Z₁ ≤ z₁.natAbs ∧ z₁.natAbs < 2 * Z₁ ∧
                          z₁.natAbs ≤ z₂.natAbs ∧ Nat.gcd b₁ z₁.natAbs = g₁),
                      (chiZ (z₁ * z₂) u : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))| ≤
                    ((16 * divisorsPow128Const * q32 (Z₀ : ℝ) * L) /
                      Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) * Real.sqrt (sqfPart u : ℝ) := by
                  refine hz1_le.trans ?_
                  have hsZZ_pos : 0 < Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) :=
                    Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hZ₁ hZ₀)
                  have hnum :
                      (4 * divisorsPow128Const * q32 (Z₀ : ℝ)) * Real.sqrt (sqfPart u : ℝ) *
                        (1 + Real.log (u : ℝ)) ≤
                      (4 * divisorsPow128Const * q32 (Z₀ : ℝ)) * Real.sqrt (sqfPart u : ℝ) *
                        (4 * L) :=
                    mul_le_mul_of_nonneg_left hlogu
                      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                        (le_trans zero_le_one divisorsPow128Const_ge_one)) (q32_nonneg _))
                        (Real.sqrt_nonneg _))
                  calc ((4 * divisorsPow128Const * q32 (Z₀ : ℝ)) * Real.sqrt (sqfPart u : ℝ) *
                          (1 + Real.log (u : ℝ))) / Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)
                      ≤ ((4 * divisorsPow128Const * q32 (Z₀ : ℝ)) * Real.sqrt (sqfPart u : ℝ) *
                          (4 * L)) / Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) :=
                        div_le_div_of_nonneg_right hnum hsZZ_pos.le
                    _ = ((16 * divisorsPow128Const * q32 (Z₀ : ℝ) * L) /
                          Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) * Real.sqrt (sqfPart u : ℝ) := by ring
                calc (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)) *
                      |(∑ z₁ ∈ (Finset.Icc (-(2 * Z₀ : ℤ)) (2 * Z₀ : ℤ)).filter (fun z₁ =>
                          Int.gcd z₁ z₂ = 1 ∧ Z₁ ≤ z₁.natAbs ∧ z₁.natAbs < 2 * Z₁ ∧
                            z₁.natAbs ≤ z₂.natAbs ∧ Nat.gcd b₁ z₁.natAbs = g₁),
                        (chiZ (z₁ * z₂) u : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))|
                    ≤ (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)) *
                        (((16 * divisorsPow128Const * q32 (Z₀ : ℝ) * L) /
                          Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) * Real.sqrt (sqfPart u : ℝ)) :=
                      mul_le_mul_of_nonneg_left hz1_le' (div_nonneg hw_nn (Nat.cast_nonneg u))
                  _ = _ := by ring
              have hsum_sqf := sum_odd_not_isSquare_sqrt_sqf_div_le hG₁_pos hG₂_le
                (min U_cut ((2 * D₀ - 1) / b))
              have hsqrt_min : Real.sqrt ((min U_cut ((2 * D₀ - 1) / b) : ℕ) : ℝ) ≤
                  Real.sqrt (U_cut : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast min_le_left U_cut ((2 * D₀ - 1) / b))
              have hq4_ZZ_pos : 0 < Real.sqrt (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) :=
                Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hZ₁ hZ₀))
              have hq4_Z_le : (q32 (Z₀ : ℝ)) ^ 8 ≤ Real.sqrt (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) := by
                rw [q32_pow_8]
                exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
                  (by exact_mod_cast Nat.le_mul_of_pos_left Z₀ hZ₁))
              calc |(∑ u ∈ U_b,
                      (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)) *
                        (∑ z₁ ∈ Z₁_g, (chiZ (z₁ * z₂) u : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ))))|
                  ≤ ∑ u ∈ U_b,
                      |(wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)) *
                        (∑ z₁ ∈ Z₁_g, (chiZ (z₁ * z₂) u : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ u ∈ U_b,
                      ((16 * divisorsPow128Const * q32 (Z₀ : ℝ) * L) /
                        Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) *
                        ((wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)) *
                          Real.sqrt (sqfPart u : ℝ)) :=
                    Finset.sum_le_sum hu_pt
                _ = ((16 * divisorsPow128Const * q32 (Z₀ : ℝ) * L) /
                      Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) *
                      (∑ u ∈ U_b,
                        (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ)) *
                          Real.sqrt (sqfPart u : ℝ)) := by
                    rw [← Finset.mul_sum]
                _ ≤ ((16 * divisorsPow128Const * q32 (Z₀ : ℝ) * L) /
                      Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) *
                      (12 * Real.sqrt (U_cut : ℝ)) :=
                    mul_le_mul_of_nonneg_left
                      (hsum_sqf.trans (mul_le_mul_of_nonneg_left hsqrt_min (by norm_num)))
                      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                        (le_trans zero_le_one divisorsPow128Const_ge_one)) (q32_nonneg _)) hL_pos.le)
                        (Real.sqrt_nonneg _))
                _ ≤ ((16 * divisorsPow128Const * q32 (Z₀ : ℝ) * L) /
                      (Real.sqrt (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ))) ^ 2) *
                      (12 * (2 * Real.sqrt (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) * L ^ 5)) := by
                    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
                    exact mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hsqrt_U (by norm_num))
                      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                        (le_trans zero_le_one divisorsPow128Const_ge_one)) (q32_nonneg _)) hL_pos.le)
                        (Real.sqrt_nonneg _))
                _ = (384 * divisorsPow128Const * L ^ 6 * q32 (Z₀ : ℝ)) /
                      Real.sqrt (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) := by
                    rw [div_mul_eq_mul_div,
                      show (16 * divisorsPow128Const * q32 (Z₀ : ℝ) * L) *
                        (12 * (2 * Real.sqrt (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) * L ^ 5)) =
                        (384 * divisorsPow128Const * L ^ 6 * q32 (Z₀ : ℝ)) *
                          Real.sqrt (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ)) by ring,
                      sq, mul_div_mul_right _ _ hq4_ZZ_pos.ne']
                _ ≤ (384 * divisorsPow128Const * L ^ 6 * q32 (Z₀ : ℝ)) / (q32 (Z₀ : ℝ)) ^ 8 :=
                    div_le_div_of_nonneg_left
                      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                        (le_trans zero_le_one divisorsPow128Const_ge_one)) (pow_nonneg hL_pos.le 6))
                        (q32_nonneg _))
                      (pow_pos hq32_pos 8) hq4_Z_le
                _ = (384 * divisorsPow128Const * L ^ 6) / (q32 (Z₀ : ℝ)) ^ 7 := by
                    rw [show (q32 (Z₀ : ℝ)) ^ 8 = (q32 (Z₀ : ℝ)) ^ 7 * q32 (Z₀ : ℝ) by ring,
                      mul_div_mul_right _ _ hq32_pos.ne']
                _ ≤ 384 * divisorsPow128Const * L ^ 6 / L ^ 35 :=
                    div_le_div_of_nonneg_left
                      (mul_nonneg (mul_nonneg (by norm_num)
                        (le_trans zero_le_one divisorsPow128Const_ge_one)) (pow_nonneg hL_pos.le 6))
                      (pow_pos hL_pos 35) hL35_q7
            exact mul_le_mul hw_le_b hu_sum_le (abs_nonneg _)
              (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
          · rw [Finset.not_nonempty_iff_eq_empty.mp hZ₁g_ne, Finset.sum_empty, abs_zero, mul_zero]
            exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (le_trans zero_le_one divisorsPow128Const_ge_one)) (pow_nonneg hL_pos.le 6))
                (pow_nonneg hL_pos.le 35))
        · have hzero : ∀ z₁ ∈ Z₁_g,
              (if b.primeFactors ⊆ (2 * ((z₁ * z₂).natAbs)).primeFactors then
                wBad (z₁ * z₂).natAbs b * uSum (z₁ * z₂) b *
                  ((1 : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))
              else 0) = 0 := by
            intro z₁ hz₁
            obtain ⟨hz₁_f, hgcd_eq⟩ := Finset.mem_filter.mp hz₁
            obtain ⟨_, _, h1lo, _, _⟩ := Finset.mem_filter.mp hz₁_f
            have hz₁_pos : 1 ≤ z₁.natAbs := hZ₁.trans h1lo
            have hnpf : ¬ b.primeFactors ⊆ (2 * ((z₁ * z₂).natAbs)).primeFactors := by
              rw [Int.natAbs_mul, primeFactors_subset_two_mul_iff_eGood hb1 hz₁_pos hz₂_pos]
              change ¬ b₁.primeFactors ⊆ insert 2 (Nat.gcd b₁ z₁.natAbs).primeFactors
              rwa [hgcd_eq]
            simp only [hnpf, ↓reduceIte]
          rw [Finset.sum_eq_zero hzero, abs_zero]
          exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
              (le_trans zero_le_one divisorsPow128Const_ge_one)) (pow_nonneg hL_pos.le 6))
              (pow_nonneg hL_pos.le 35))
      have hb₁_div_card : (b₁.divisors.card : ℝ) ≤ (b.divisors.card : ℝ) := by
        have hsub : b₁.divisors ⊆ b.divisors := fun d hd =>
          Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hb₁_dvd_b, by omega⟩
        exact_mod_cast Finset.card_le_card hsub
      calc |(∑ g₁ ∈ b₁.divisors,
              ∑ z₁ ∈ (Z₁_fib z₂).filter (fun z₁ => Nat.gcd b₁ z₁.natAbs = g₁),
                if b.primeFactors ⊆ (2 * ((z₁ * z₂).natAbs)).primeFactors then
                  wBad (z₁ * z₂).natAbs b * uSum (z₁ * z₂) b *
                    ((1 : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))
                else 0)|
          ≤ ∑ g₁ ∈ b₁.divisors,
              |(∑ z₁ ∈ (Z₁_fib z₂).filter (fun z₁ => Nat.gcd b₁ z₁.natAbs = g₁),
                if b.primeFactors ⊆ (2 * ((z₁ * z₂).natAbs)).primeFactors then
                  wBad (z₁ * z₂).natAbs b * uSum (z₁ * z₂) b *
                    ((1 : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))
                else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _g₁ ∈ b₁.divisors,
              ((b.divisors.card : ℝ) / Real.sqrt (b : ℝ)) *
                (384 * divisorsPow128Const * L ^ 6 / L ^ 35) :=
            Finset.sum_le_sum hg₁_bound
        _ = (b₁.divisors.card : ℝ) *
              (((b.divisors.card : ℝ) / Real.sqrt (b : ℝ)) *
                (384 * divisorsPow128Const * L ^ 6 / L ^ 35)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (b.divisors.card : ℝ) *
              (((b.divisors.card : ℝ) / Real.sqrt (b : ℝ)) *
                (384 * divisorsPow128Const * L ^ 6 / L ^ 35)) :=
            mul_le_mul_of_nonneg_right hb₁_div_card
              (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
                (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                  (le_trans zero_le_one divisorsPow128Const_ge_one)) (pow_nonneg hL_pos.le 6))
                  (pow_nonneg hL_pos.le 35)))
        _ = (((b.divisors.card : ℝ) ^ 2) / Real.sqrt (b : ℝ)) *
              (384 * divisorsPow128Const * L ^ 6 / L ^ 35) := by ring
    have hZ₂_card : (Z₂_set.card : ℝ) ≤ 5 * (Z₀ : ℝ) := by
      have hnat : Z₂_set.card ≤ 5 * Z₀ := by
        have h1 : Z₂_set.card ≤ (Finset.Icc (-(2 * Z₀ : ℤ)) (2 * Z₀ : ℤ)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Int.card_Icc] at h1
        omega
      exact_mod_cast hnat
    have hb_sum_le := sum_b_divisors_sq_div_sqrt_le hL_ge32 (min_le_left _ _ : R_b ≤ Nat.floor (L ^ 45))
    calc |(∑ z₂ ∈ Z₂_set, ∑ b ∈ Finset.Icc (1 : ℕ) R_b,
            ∑ z₁ ∈ Z₁_fib z₂,
              if b.primeFactors ⊆ (2 * ((z₁ * z₂).natAbs)).primeFactors then
                wBad (z₁ * z₂).natAbs b * uSum (z₁ * z₂) b *
                  ((1 : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))
              else 0)|
        ≤ ∑ z₂ ∈ Z₂_set, ∑ b ∈ Finset.Icc (1 : ℕ) R_b,
            |(∑ z₁ ∈ Z₁_fib z₂,
              if b.primeFactors ⊆ (2 * ((z₁ * z₂).natAbs)).primeFactors then
                wBad (z₁ * z₂).natAbs b * uSum (z₁ * z₂) b *
                  ((1 : ℝ) / Real.sqrt (((z₁ * z₂).natAbs : ℝ)))
              else 0)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _z₂ ∈ Z₂_set, ∑ b ∈ Finset.Icc (1 : ℕ) R_b,
            (((b.divisors.card : ℝ) ^ 2) / Real.sqrt (b : ℝ)) *
              (384 * divisorsPow128Const * L ^ 6 / L ^ 35) :=
          Finset.sum_le_sum fun z₂ hz₂ => Finset.sum_le_sum fun b hb => hz₂_b_bound z₂ hz₂ b hb
      _ = (Z₂_set.card : ℝ) *
            ((∑ b ∈ Finset.Icc (1 : ℕ) R_b, ((b.divisors.card : ℝ) ^ 2) / Real.sqrt (b : ℝ)) *
              (384 * divisorsPow128Const * L ^ 6 / L ^ 35)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      _ ≤ (5 * (Z₀ : ℝ)) *
            ((2 * divisorsPow64Const * L ^ 25) * (384 * divisorsPow128Const * L ^ 6 / L ^ 35)) :=
          mul_le_mul hZ₂_card
            (mul_le_mul_of_nonneg_right hb_sum_le
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (le_trans zero_le_one divisorsPow128Const_ge_one)) (pow_nonneg hL_pos.le 6))
                (pow_nonneg hL_pos.le 35)))
            (mul_nonneg (Finset.sum_nonneg fun _ _ =>
              div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (le_trans zero_le_one divisorsPow128Const_ge_one)) (pow_nonneg hL_pos.le 6))
                (pow_nonneg hL_pos.le 35)))
            (mul_nonneg (by norm_num) (Nat.cast_nonneg Z₀))
      _ = pieceDShellConst * (Z₀ : ℝ) / L ^ 4 := by
          have hnum_eq :
              (5 * (Z₀ : ℝ)) *
                ((2 * divisorsPow64Const * L ^ 25) *
                  (384 * divisorsPow128Const * L ^ 6 / L ^ 35)) =
              ((pieceDShellConst * (Z₀ : ℝ)) * L ^ 31) / (L ^ 4 * L ^ 31) := by
            unfold pieceDShellConst; ring
          rw [hnum_eq, mul_div_mul_right _ _ (pow_ne_zero 31 hL_pos.ne')]
  have hsum_rel : (∑ z ∈ Z_rel, fD z) = (∑ z ∈ Z_sh, fD z) + (∑ z ∈ Z_sq, fD z) := by
    rw [hrel_split, Finset.sum_union hrel_disj]
  have hsub_eq : (∑ z ∈ Z_sh, fD z) = (∑ z ∈ Z_rel, fD z) - (∑ z ∈ Z_sq, fD z) := by
    linarith
  calc |(∑ z ∈ Z_sh, fD z)|
      = |(∑ z ∈ Z_rel, fD z) - (∑ z ∈ Z_sq, fD z)| := by rw [hsub_eq]
    _ ≤ |(∑ z ∈ Z_rel, fD z)| + |(∑ z ∈ Z_sq, fD z)| := abs_sub _ _
    _ ≤ |(∑ z ∈ Z_rel, fD z)| + (∑ z ∈ Z_sq, |fD z|) :=
        add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (pieceDShellConst * (Z₀ : ℝ) / L ^ 4) + (64 * L ^ 91) := add_le_add hrel_bound hsq_err
    _ = 64 * L ^ 91 + pieceDShellConst * (Z₀ : ℝ) / L ^ 4 := by ring


private def s5QuadMainConst : ℝ :=
  6912 * (20 * wBadTailConst + 12544 * divisorsPow16Const + 20 + 5 * pieceDShellConst)

private lemma s5QuadMainConst_pos : 0 < s5QuadMainConst := by
  unfold s5QuadMainConst
  have h1 := wBadTailConst_pos
  have h2 := divisorsPow16Const_ge_one
  have h3 := pieceDShellConst_pos
  positivity

private lemma reindex_d_to_bad_good_le (zz : ℤ) {D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Ico D₀ (2 * D₀),
      wBad N (eBad (2 * N) d) * wGood zz (eGood (2 * N) d)) ≤
    ∑ b ∈ (Finset.Icc (1 : ℕ) (2 * D₀)).filter
        (fun b => b.primeFactors ⊆ (2 * N).primeFactors),
      wBad N b *
        (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b), wGood zz m) := by
  let M := 2 * N
  have hM_pos : 1 ≤ M := by dsimp [M]; omega
  let B_all := (Finset.Icc (1 : ℕ) (2 * D₀)).filter (fun b => b.primeFactors ⊆ M.primeFactors)
  let G_int (b : ℕ) := Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b)
  let Pairs := B_all.sigma G_int
  let φ : ℕ → Σ _ : ℕ, ℕ := fun d => ⟨eBad M d, eGood M d⟩
  have hinj : ∀ d₁ ∈ Finset.Ico D₀ (2 * D₀), ∀ d₂ ∈ Finset.Ico D₀ (2 * D₀),
      φ d₁ = φ d₂ → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 : 1 ≤ d₁ := hD₀.trans (Finset.mem_Ico.mp hd₁).1
    have h2 : 1 ≤ d₂ := hD₀.trans (Finset.mem_Ico.mp hd₂).1
    have he1 : eBad M d₁ = eBad M d₂ := congrArg Sigma.fst heq
    have he2 : eGood M d₁ = eGood M d₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    calc d₁ = eBad M d₁ * eGood M d₁ := (eBad_mul_eGood h1).symm
      _ = eBad M d₂ * eGood M d₂ := by rw [he1, he2]
      _ = d₂ := eBad_mul_eGood h2
  have hsub : (Finset.Ico D₀ (2 * D₀)).image φ ⊆ Pairs := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Ico.mp hd
    have hd1 : 1 ≤ d := hD₀.trans hd_lo
    have hbg : eBad M d * eGood M d = d := eBad_mul_eGood hd1
    have hb1 : 1 ≤ eBad M d := eBad_pos M d
    have hg1 : 1 ≤ eGood M d := eGood_pos M d
    have hb_hi : eBad M d ≤ 2 * D₀ :=
      (Nat.le_mul_of_pos_right _ hg1).trans (hbg.le.trans hd_hi.le)
    have hg_lo : (D₀ + eBad M d - 1) / eBad M d ≤ eGood M d := by
      have hlt : D₀ + eBad M d - 1 < (eGood M d + 1) * eBad M d := by
        have : D₀ ≤ eGood M d * eBad M d := by rw [mul_comm, hbg]; exact hd_lo
        have : (eGood M d + 1) * eBad M d = eGood M d * eBad M d + eBad M d := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb1).mpr hlt)
    have hg_hi : eGood M d ≤ (2 * D₀ - 1) / eBad M d :=
      (Nat.le_div_iff_mul_le hb1).mpr (by rw [mul_comm, hbg]; omega)
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb_hi⟩, primeFactors_eBad_subset hM_pos⟩,
       Finset.mem_Icc.mpr ⟨hg_lo, hg_hi⟩⟩
  have hnn : ∀ p ∈ Pairs, p ∉ (Finset.Ico D₀ (2 * D₀)).image φ →
      0 ≤ wBad N p.1 * wGood zz p.2 := by
    intro p hp _
    obtain ⟨hb, hg⟩ := Finset.mem_sigma.mp hp
    have hb1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hG₁ : 1 ≤ (D₀ + p.1 - 1) / p.1 := Nat.div_pos (by omega) hb1
    have hg1 : 1 ≤ p.2 := hG₁.trans (Finset.mem_Icc.mp hg).1
    exact mul_nonneg (wBad_nonneg N p.1) (wGood_nonneg zz hg1)
  calc (∑ d ∈ Finset.Ico D₀ (2 * D₀),
          wBad N (eBad M d) * wGood zz (eGood M d))
      = ∑ p ∈ (Finset.Ico D₀ (2 * D₀)).image φ, wBad N p.1 * wGood zz p.2 := by
          rw [Finset.sum_image hinj]
    _ ≤ ∑ p ∈ Pairs, wBad N p.1 * wGood zz p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    _ = ∑ b ∈ B_all, wBad N b * (∑ m ∈ G_int b, wGood zz m) := by
          rw [Finset.sum_sigma]
          exact Finset.sum_congr rfl fun b _ => by dsimp; rw [← Finset.mul_sum]

private def zHalfShell (Z₀ v : ℕ) : Finset (ℤ × ℤ) :=
  (zHalfSet Z₀).filter (fun z => 2 ^ v ≤ z.1.natAbs ∧ z.1.natAbs < 2 * 2 ^ v)

private lemma sum_zHalfSet_eq_sum_shells (Z₀ : ℕ) (f : ℤ × ℤ → ℝ) :
    (∑ z ∈ zHalfSet Z₀, f z) =
      ∑ v ∈ Finset.range (Nat.log 2 (2 * Z₀) + 1), ∑ z ∈ zHalfShell Z₀ v, f z := by
  let K_v := Nat.log 2 (2 * Z₀)
  have hpart : zHalfSet Z₀ = (Finset.range (K_v + 1)).biUnion (zHalfShell Z₀) := by
    ext z
    simp only [zHalfShell, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hz
      obtain ⟨_, _, hz1, _, _, hz_le, _, hz2_hi⟩ := Finset.mem_filter.mp hz
      have hz1_pos : 1 ≤ z.1.natAbs := Int.natAbs_pos.mpr hz1
      have hz1_le : z.1.natAbs ≤ 2 * Z₀ := hz_le.trans hz2_hi.le
      let v := Nat.log 2 z.1.natAbs
      have hhi : z.1.natAbs < 2 * 2 ^ v := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z.1.natAbs
        rwa [pow_succ, mul_comm] at this
      exact ⟨v, Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hz1_le), hz,
        Nat.pow_log_le_self 2 (by omega), hhi⟩
    · rintro ⟨_, _, hz, _, _⟩; exact hz
  have hdisj : ((Finset.range (K_v + 1) : Set ℕ)).PairwiseDisjoint (zHalfShell Z₀) := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (v₁ + 1) ≤ 2 ^ v₂ := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ] at this; omega
    · have : 2 ^ (v₂ + 1) ≤ 2 ^ v₁ := Nat.pow_le_pow_right (by norm_num) hgt
      rw [pow_succ] at this; omega
  conv_lhs => rw [hpart]
  exact Finset.sum_biUnion hdisj

private lemma card_s5Triples_le_quad_x {B : ℝ} (hB_large : Real.exp 32 ≤ B)
    {X₀ Z₀ E₀ A₀ : ℕ} (hX₀ : 1 ≤ X₀) (hZ₀ : 1 ≤ Z₀) (hE₀ : 1 ≤ E₀) (hA₀ : 1 ≤ A₀)
    (hX_B : (X₀ : ℝ) ≤ 2 * B) (hZ_B : (Z₀ : ℝ) ≤ 2 * B)
    (hZ_large : 16 * (Real.log B) ^ 160 ≤ (Z₀ : ℝ)) :
    ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) ≤
      s5QuadMainConst *
        (1 + Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1)) *
        (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
      51840 * (Real.log B) ^ 2 * (Z₀ : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ) := by
  let L := Real.log B
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have hL_pos : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hB_ge_512 : (512 : ℝ) ≤ B := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
    have hexp : (Real.exp 1) ^ 32 = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (512 : ℝ) ≤ (2 : ℝ) ^ 32 by norm_num]
  let U_arg : ℝ := max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1
  have hlogU_nn : 0 ≤ Real.log U_arg := Real.log_nonneg (le_max_right _ _)
  by_cases hgt : 16 * X₀ ^ 2 * Z₀ < E₀ * A₀
  · rw [s5Triples_eq_empty_of_gt hgt, Finset.card_empty, Nat.cast_zero]
    have hs5 := s5QuadMainConst_pos
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs5.le (by linarith))
        (Nat.cast_nonneg E₀)) (Nat.cast_nonneg A₀)) (Nat.cast_nonneg Z₀))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
        (Nat.cast_nonneg _))
  · have hgt : E₀ * A₀ ≤ 16 * X₀ ^ 2 * Z₀ := Nat.le_of_not_lt hgt
    let D₀ : ℕ := min E₀ A₀
    have hD₀ : 1 ≤ D₀ := le_min hE₀ hA₀
    have h2D₀_pos : 1 ≤ 2 * D₀ := by omega
    have h2D₀_B4 : ((2 * D₀ : ℕ) : ℝ) ≤ B ^ 4 := by
      have hD_sq : D₀ * D₀ ≤ 16 * X₀ ^ 2 * Z₀ := by
        calc D₀ * D₀ ≤ E₀ * A₀ := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
          _ ≤ 16 * X₀ ^ 2 * Z₀ := hgt
      have hD_sq_r : ((2 * D₀ : ℕ) : ℝ) ^ 2 ≤ (B ^ 4) ^ 2 := by
        have hc : (D₀ : ℝ) ^ 2 ≤ 16 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) := by
          have : ((D₀ * D₀ : ℕ) : ℝ) ≤ ((16 * X₀ ^ 2 * Z₀ : ℕ) : ℝ) := by exact_mod_cast hD_sq
          push_cast at this; linarith
        have hB1 : (1 : ℝ) ≤ B := by linarith
        have hB5 : (512 : ℝ) ≤ B ^ 5 := by
          have : B ^ (1 : ℕ) ≤ B ^ (5 : ℕ) := pow_le_pow_right₀ hB1 (by omega)
          linarith
        calc ((2 * D₀ : ℕ) : ℝ) ^ 2
            = 4 * (D₀ : ℝ) ^ 2 := by push_cast; ring
          _ ≤ 4 * (16 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) := by linarith
          _ ≤ 4 * (16 * (2 * B) ^ 2 * (2 * B)) := by
              have hX2 : (X₀ : ℝ) ^ 2 ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg X₀) hX_B 2
              have hXZ : (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ≤ (2 * B) ^ 2 * (2 * B) :=
                mul_le_mul hX2 hZ_B (Nat.cast_nonneg Z₀) (by positivity)
              linarith
          _ = 512 * B ^ 3 := by ring
          _ ≤ B ^ 5 * B ^ 3 := mul_le_mul_of_nonneg_right hB5 (pow_nonneg hB_pos.le 3)
          _ = (B ^ 4) ^ 2 := by ring
      have hsq := Real.sqrt_le_sqrt hD_sq_r
      rw [Real.sqrt_sq (Nat.cast_nonneg (2 * D₀)), Real.sqrt_sq (pow_nonneg hB_pos.le 4)] at hsq
      exact hsq
    have hlog2D₀ : 1 + Real.log ((2 * D₀ : ℕ) : ℝ) ≤ 5 * L := by
      have h1 : Real.log ((2 * D₀ : ℕ) : ℝ) ≤ 4 * L := by
        calc Real.log ((2 * D₀ : ℕ) : ℝ)
            ≤ Real.log (B ^ 4) := Real.log_le_log (by exact_mod_cast h2D₀_pos) h2D₀_B4
          _ = 4 * L := by dsimp [L]; rw [Real.log_pow]; norm_num
      linarith
    -- Pointwise bound inside card_s5Triples_le_four_half
    let Λ : ℝ := 9 + 2 * Real.log U_arg
    have hΛ_nn : 0 ≤ Λ := by dsimp [Λ]; linarith
    have hΛ_le : Λ ≤ 9 * (1 + Real.log U_arg) := by dsimp [Λ]; linarith
    have hΛ_le_9L : Λ ≤ 9 * L := by
      have hU_B4 : U_arg ≤ B ^ 4 := by
        have hEA_ge1 : (1 : ℝ) ≤ (E₀ : ℝ) * (A₀ : ℝ) := by
          exact_mod_cast Nat.mul_pos hE₀ hA₀
        have h1 : (32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ)) ≤ B ^ 4 := by
          calc (32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))
              ≤ (32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one hEA_ge1
            _ ≤ 32 * (2 * B) ^ 2 * (2 * B) := by
                rw [div_one]
                have hX2 : (X₀ : ℝ) ^ 2 ≤ (2 * B) ^ 2 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg X₀) hX_B 2
                have hXZ : (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ≤ (2 * B) ^ 2 * (2 * B) :=
                  mul_le_mul hX2 hZ_B (Nat.cast_nonneg Z₀) (by positivity)
                linarith
            _ = 256 * B ^ 3 := by ring
            _ ≤ B * B ^ 3 :=
                mul_le_mul_of_nonneg_right (by linarith : (256 : ℝ) ≤ B) (pow_nonneg hB_pos.le 3)
            _ = B ^ 4 := by ring
        have h1_B4 : (1 : ℝ) ≤ B ^ 4 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ B)
        exact max_le h1 h1_B4
      have hlog_U : Real.log U_arg ≤ 4 * L := by
        calc Real.log U_arg
            ≤ Real.log (B ^ 4) :=
              Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hU_B4
          _ = 4 * L := by dsimp [L]; rw [Real.log_pow]; norm_num
      dsimp [Λ]; linarith
    have hstep1 :
        ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) ≤
          (768 * Λ * (E₀ : ℝ) * (A₀ : ℝ)) *
            (∑ z ∈ zHalfSet Z₀,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ d ∈ Finset.Ico D₀ (2 * D₀),
                  wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) d) *
                    wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) d))) +
          (16 * Λ) * (∑ _z ∈ zHalfSet Z₀, ∑ d ∈ Finset.Ico D₀ (2 * D₀), (d.divisors.card : ℝ)) := by
      have hhalf := card_s5Triples_le_four_half X₀ Z₀ E₀ A₀
      change ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) ≤
        4 * ∑ z ∈ zHalfSet Z₀, ∑ d ∈ Finset.Ico D₀ (2 * D₀), _ at hhalf
      refine hhalf.trans ?_
      have hpt : ∀ z ∈ zHalfSet Z₀,
          (∑ d ∈ Finset.Ico D₀ (2 * D₀),
            (((intBox2 (2 * X₀)).filter fun x =>
                Int.gcd x.1 x.2 = 1 ∧ (d : ℤ) ∣ sQuad z x ∧
                  (sQuad z x).natAbs ≤ 4 * E₀ * A₀).card : ℝ)) ≤
          (Λ * (192 * (E₀ : ℝ) * (A₀ : ℝ))) *
            (((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              (∑ d ∈ Finset.Ico D₀ (2 * D₀),
                wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) d) *
                  wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) d))) +
          (4 * Λ) * (∑ d ∈ Finset.Ico D₀ (2 * D₀), (d.divisors.card : ℝ)) := by
        intro z hz
        obtain ⟨_, hz_cop, hz1, hz2, _, hz_le, _, hz2_hi⟩ := Finset.mem_filter.mp hz
        calc (∑ d ∈ Finset.Ico D₀ (2 * D₀),
                (((intBox2 (2 * X₀)).filter fun x =>
                    Int.gcd x.1 x.2 = 1 ∧ (d : ℤ) ∣ sQuad z x ∧
                      (sQuad z x).natAbs ≤ 4 * E₀ * A₀).card : ℝ))
            ≤ ∑ d ∈ Finset.Ico D₀ (2 * D₀),
                ((Λ * (192 * (E₀ : ℝ) * (A₀ : ℝ)) *
                    ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))) *
                  (wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) d) *
                    wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) d)) +
                  (4 * Λ) * (d.divisors.card : ℝ)) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd1 : 1 ≤ d := hD₀.trans (Finset.mem_Ico.mp hd).1
              have hp := card_prim_sQuad_dvd_hyperbola_pointwise_le hz_cop hz1 hz2 hz_le hz2_hi
                hX₀ hZ₀ hE₀ hA₀ hd1
              refine hp.trans (le_of_eq ?_)
              dsimp [Λ, U_arg, wBad, wGood]; ring
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      calc 4 * ∑ z ∈ zHalfSet Z₀, ∑ d ∈ Finset.Ico D₀ (2 * D₀),
              (((intBox2 (2 * X₀)).filter fun x =>
                  Int.gcd x.1 x.2 = 1 ∧ (d : ℤ) ∣ sQuad z x ∧
                    (sQuad z x).natAbs ≤ 4 * E₀ * A₀).card : ℝ)
          ≤ 4 * ∑ z ∈ zHalfSet Z₀,
              ((Λ * (192 * (E₀ : ℝ) * (A₀ : ℝ))) *
                (((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                  (∑ d ∈ Finset.Ico D₀ (2 * D₀),
                    wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) d) *
                      wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) d))) +
              (4 * Λ) * (∑ d ∈ Finset.Ico D₀ (2 * D₀), (d.divisors.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    -- Boundary term bound
    have hbd_bound :
        (16 * Λ) * (∑ _z ∈ zHalfSet Z₀, ∑ d ∈ Finset.Ico D₀ (2 * D₀), (d.divisors.card : ℝ)) ≤
          51840 * L ^ 2 * (Z₀ : ℝ) ^ 2 * (D₀ : ℝ) := by
      have hcard_z : ((zHalfSet Z₀).card : ℝ) ≤ 36 * (Z₀ : ℝ) ^ 2 := by
        have h1 : (zHalfSet Z₀).card ≤ 36 * Z₀ ^ 2 := by
          calc (zHalfSet Z₀).card
              ≤ (intBox2 (2 * Z₀)).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ ≤ 9 * (2 * Z₀) ^ 2 := card_intBox2_le_nine_sq (by omega)
            _ = 36 * Z₀ ^ 2 := by ring
        have hc : ((zHalfSet Z₀).card : ℝ) ≤ ((36 * Z₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at hc; exact hc
      have hd_sum :
          (∑ d ∈ Finset.Ico D₀ (2 * D₀), (d.divisors.card : ℝ)) ≤ 10 * L * (D₀ : ℝ) := by
        have hsub : Finset.Ico D₀ (2 * D₀) ⊆ Finset.Icc 1 (2 * D₀) := fun d hd =>
          Finset.mem_Icc.mpr ⟨hD₀.trans (Finset.mem_Ico.mp hd).1, (Finset.mem_Ico.mp hd).2.le⟩
        calc (∑ d ∈ Finset.Ico D₀ (2 * D₀), (d.divisors.card : ℝ))
            ≤ ∑ d ∈ Finset.Icc 1 (2 * D₀), (d.divisors.card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
          _ ≤ ((2 * D₀ : ℕ) : ℝ) * (1 + Real.log ((2 * D₀ : ℕ) : ℝ)) :=
              sum_divisors_card_Icc_le h2D₀_pos
          _ ≤ ((2 * D₀ : ℕ) : ℝ) * (5 * L) :=
              mul_le_mul_of_nonneg_left hlog2D₀ (Nat.cast_nonneg _)
          _ = 10 * L * (D₀ : ℝ) := by push_cast; ring
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (16 * Λ) * (((zHalfSet Z₀).card : ℝ) *
              (∑ d ∈ Finset.Ico D₀ (2 * D₀), (d.divisors.card : ℝ)))
          ≤ (16 * (9 * L)) * ((36 * (Z₀ : ℝ) ^ 2) * (10 * L * (D₀ : ℝ))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hΛ_le_9L (by norm_num))
              (mul_le_mul hcard_z hd_sum
                (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
              (mul_nonneg (Nat.cast_nonneg _)
                (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
              (by positivity)
        _ = 51840 * L ^ 2 * (Z₀ : ℝ) ^ 2 * (D₀ : ℝ) := by ring
    -- Main sum re-indexed into (b, m) and split into Piece A + (Piece B, C, D)
    let R_b : ℕ := min (Nat.floor (L ^ 45)) (2 * D₀)
    let B_head (z : ℤ × ℤ) : Finset ℕ :=
      (Finset.Icc (1 : ℕ) R_b).filter
        (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors)
    let B_tail (z : ℤ × ℤ) : Finset ℕ :=
      (Finset.Icc (1 : ℕ) (2 * D₀)).filter
        (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors ∧
          Nat.floor (L ^ 45) < b)
    have hsplit_main :
        (∑ z ∈ zHalfSet Z₀,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ d ∈ Finset.Ico D₀ (2 * D₀),
              wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) d) *
                wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) d))) ≤
        (∑ z ∈ zHalfSet Z₀,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ b ∈ B_tail z,
              wBad (z.1 * z.2).natAbs b *
                (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b),
                  wGood (z.1 * z.2) m))) +
        (∑ z ∈ zHalfSet Z₀,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ b ∈ B_head z,
              wBad (z.1 * z.2).natAbs b *
                (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b),
                  wGood (z.1 * z.2) m))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨_, _, hz1, hz2, _, _, _, _⟩ := Finset.mem_filter.mp hz
      have hN_pos : 1 ≤ (z.1 * z.2).natAbs := Int.natAbs_pos.mpr (mul_ne_zero hz1 hz2)
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (Real.sqrt_nonneg _))
      refine (reindex_d_to_bad_good_le (z.1 * z.2) hD₀ hN_pos).trans (le_of_eq ?_)
      have hunion :
          (Finset.Icc (1 : ℕ) (2 * D₀)).filter
            (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors) =
          B_tail z ∪ B_head z := by
        ext b
        simp only [B_tail, B_head, R_b, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hb1, hb2⟩, hpf⟩
          by_cases hlt : Nat.floor (L ^ 45) < b
          · exact Or.inl ⟨⟨hb1, hb2⟩, hpf, hlt⟩
          · exact Or.inr ⟨⟨hb1, le_min (Nat.le_of_not_lt hlt) hb2⟩, hpf⟩
        · rintro (⟨⟨hb1, hb2⟩, hpf, _⟩ | ⟨⟨hb1, hbR⟩, hpf⟩)
          · exact ⟨⟨hb1, hb2⟩, hpf⟩
          · exact ⟨⟨hb1, hbR.trans (min_le_right _ _)⟩, hpf⟩
      have hdisj : Disjoint (B_tail z) (B_head z) := by
        rw [Finset.disjoint_left]; intro b h1 h2
        have hlt := (Finset.mem_filter.mp h1).2.2
        have hle := ((Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).2).trans (min_le_left _ _)
        omega
      rw [hunion, Finset.sum_union hdisj]
    -- Piece A bound (b > ⌊L^45⌋₊)
    have hpieceA :
        (∑ z ∈ zHalfSet Z₀,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ b ∈ B_tail z,
              wBad (z.1 * z.2).natAbs b *
                (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b),
                  wGood (z.1 * z.2) m))) ≤
        20 * wBadTailConst * (Z₀ : ℝ) := by
      let Z_box := (intBox2 (2 * Z₀)).filter fun z =>
        Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0
      have hsub_z : zHalfSet Z₀ ⊆ Z_box := fun z hz => by
        obtain ⟨hbox, hcop, hz1, hz2, _⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hbox, hcop, hz1, hz2⟩
      have hpt_z : ∀ z ∈ zHalfSet Z₀,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ b ∈ B_tail z,
              wBad (z.1 * z.2).natAbs b *
                (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b),
                  wGood (z.1 * z.2) m)) ≤
          (20 * L ^ 2) *
            (((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              (∑ b ∈ B_tail z, wBad (z.1 * z.2).natAbs b)) := by
        intro z hz
        obtain ⟨_, _, hz1, hz2, hnsq, hz_le, _, hz2_hi⟩ := Finset.mem_filter.mp hz
        have hgm_bound : ∀ b ∈ B_tail z,
            (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b), wGood (z.1 * z.2) m) ≤
              20 * L ^ 2 := by
          intro b hb
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
          have hG₁_b : 1 ≤ (D₀ + b - 1) / b := by
            refine Nat.div_pos ?_ hb1
            omega
          have hsub_m : Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) ⊆
              Finset.Icc 1 (2 * D₀) := fun m hm =>
            Finset.mem_Icc.mpr ⟨hG₁_b.trans (Finset.mem_Icc.mp hm).1,
              (Finset.mem_Icc.mp hm).2.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))⟩
          have h4N_B3 : 4 * (((z.1 * z.2).natAbs : ℝ)) ≤ B ^ 3 := by
            have hN_le : (z.1 * z.2).natAbs ≤ 4 * Z₀ ^ 2 := by
              rw [Int.natAbs_mul]; nlinarith
            have hc : (((z.1 * z.2).natAbs : ℝ)) ≤ 4 * (Z₀ : ℝ) ^ 2 := by
              have : (((z.1 * z.2).natAbs : ℝ)) ≤ ((4 * Z₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hN_le
              push_cast at this; exact this
            calc 4 * (((z.1 * z.2).natAbs : ℝ))
                ≤ 4 * (4 * (Z₀ : ℝ) ^ 2) := by linarith
              _ ≤ 16 * (2 * B) ^ 2 := by
                  have : (Z₀ : ℝ) ^ 2 ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Z₀) hZ_B 2
                  linarith
              _ = 64 * B ^ 2 := by ring
              _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right (by linarith : (64 : ℝ) ≤ B) (sq_nonneg B)
              _ = B ^ 3 := by ring
          have hlog4N : 5 + Real.log (4 * (((z.1 * z.2).natAbs : ℝ))) ≤ 4 * L := by
            have hN_pos : 0 < 4 * (((z.1 * z.2).natAbs : ℝ)) := by
              have : 1 ≤ (z.1 * z.2).natAbs := Int.natAbs_pos.mpr (mul_ne_zero hz1 hz2)
              positivity
            have h1 : Real.log (4 * (((z.1 * z.2).natAbs : ℝ))) ≤ 3 * L := by
              calc Real.log (4 * (((z.1 * z.2).natAbs : ℝ)))
                  ≤ Real.log (B ^ 3) := Real.log_le_log hN_pos h4N_B3
                _ = 3 * L := by dsimp [L]; rw [Real.log_pow]; norm_num
            linarith
          calc (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b), wGood (z.1 * z.2) m)
              ≤ ∑ m ∈ Finset.Icc 1 (2 * D₀), wGood (z.1 * z.2) m :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_m
                  (fun m hm _ => wGood_nonneg _ (Finset.mem_Icc.mp hm).1)
            _ ≤ (5 + Real.log (4 * (((z.1 * z.2).natAbs : ℝ)))) *
                  (1 + Real.log ((2 * D₀ : ℕ) : ℝ)) :=
                sum_conv_chiZ_div_le (mul_ne_zero hz1 hz2) hnsq h2D₀_pos
            _ ≤ (4 * L) * (5 * L) :=
                mul_le_mul hlog4N hlog2D₀
                  (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast h2D₀_pos)))
                  (by positivity)
            _ = 20 * L ^ 2 := by ring
        calc ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              (∑ b ∈ B_tail z,
                wBad (z.1 * z.2).natAbs b *
                  (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b),
                    wGood (z.1 * z.2) m))
            ≤ ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ B_tail z, wBad (z.1 * z.2).natAbs b * (20 * L ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun b hb =>
                  mul_le_mul_of_nonneg_left (hgm_bound b hb) (wBad_nonneg _ _))
                (div_nonneg zero_le_one (Real.sqrt_nonneg _))
          _ = (20 * L ^ 2) *
                (((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                  (∑ b ∈ B_tail z, wBad (z.1 * z.2).natAbs b)) := by
              rw [← Finset.sum_mul]; ring
      calc (∑ z ∈ zHalfSet Z₀,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ B_tail z,
                  wBad (z.1 * z.2).natAbs b *
                    (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b),
                      wGood (z.1 * z.2) m)))
          ≤ (20 * L ^ 2) *
              (∑ z ∈ zHalfSet Z₀,
                ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                  (∑ b ∈ B_tail z, wBad (z.1 * z.2).natAbs b)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_z
        _ ≤ (20 * L ^ 2) *
              (∑ z ∈ Z_box,
                ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                  (∑ b ∈ B_tail z, wBad (z.1 * z.2).natAbs b)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_z fun _ _ _ =>
                mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
                  (Finset.sum_nonneg fun _ _ => wBad_nonneg _ _))
              (by positivity)
        _ ≤ (20 * L ^ 2) * (wBadTailConst * (Z₀ : ℝ) / L ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_z_b_wBad_tail_le hL_ge32 Z₀ (2 * D₀)) (by positivity)
        _ = 20 * wBadTailConst * (Z₀ : ℝ) := by
            have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
            rw [mul_div_assoc', show (20 * L ^ 2) * (wBadTailConst * (Z₀ : ℝ)) =
              (20 * wBadTailConst * (Z₀ : ℝ)) * L ^ 2 by ring, mul_div_cancel_right₀ _ hL2_ne]
    -- Head sum (b ≤ R_b): partition zHalfSet Z₀ into dyadic z₁-shells Z_sh v
    have hpieceBCD :
        (∑ z ∈ zHalfSet Z₀,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ b ∈ B_head z,
              wBad (z.1 * z.2).natAbs b *
                (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b),
                  wGood (z.1 * z.2) m))) ≤
        (12544 * divisorsPow16Const + 20 + 5 * pieceDShellConst) * (Z₀ : ℝ) := by
      let K_v : ℕ := Nat.log 2 (2 * Z₀)
      let Z_sh (v : ℕ) : Finset (ℤ × ℤ) := zHalfShell Z₀ v
      have hKv_card : ((K_v + 1 : ℕ) : ℝ) ≤ 5 * L := by
        have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
          have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
          rw [Real.exp_neg] at h; linarith
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hp := Real.exp_pos (1 / 2 : ℝ)
          have hm := mul_le_mul_of_nonneg_left h1 hp.le
          rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
        have hexp_K : Real.exp ((K_v : ℝ) * (1 / 2 : ℝ)) ≤ Real.exp (2 * L) := by
          rw [Real.exp_nat_mul]
          calc (Real.exp (1 / 2 : ℝ)) ^ K_v
              ≤ (2 : ℝ) ^ K_v := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_half K_v
            _ ≤ ((2 * Z₀ : ℕ) : ℝ) := by
                exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * Z₀ ≠ 0)
            _ ≤ 4 * B := by push_cast; linarith
            _ ≤ B * B := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ B) hB_pos.le
            _ = Real.exp (2 * L) := by
                dsimp [L]; rw [two_mul, Real.exp_add, Real.exp_log hB_pos]
        have hK_le : (K_v : ℝ) ≤ 4 * L := by
          have := Real.exp_le_exp.mp hexp_K; linarith
        push_cast; linarith
      have hshell_bound : ∀ v ∈ Finset.range (K_v + 1),
          (∑ z ∈ Z_sh v,
            ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              (∑ b ∈ B_head z,
                wBad (z.1 * z.2).natAbs b *
                  (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b),
                    wGood (z.1 * z.2) m))) ≤
          7 * (∑ z ∈ Z_sh v,
                ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                  (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b)) +
          (64 * L ^ 91 + pieceDShellConst * (Z₀ : ℝ) / L ^ 4) := by
        intro v hv
        let Z₁ : ℕ := 2 ^ v
        have hZ₁ : 1 ≤ Z₁ := Nat.one_le_pow v 2 (by norm_num)
        have hZ₁_hi : Z₁ ≤ 2 * Z₀ :=
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ (Finset.mem_range.mp hv))).trans
            (Nat.pow_log_le_self 2 (by omega : 2 * Z₀ ≠ 0))
        let U_cut : ℕ := Nat.floor (Real.sqrt ((Z₁ * Z₀ : ℕ) : ℝ) * L ^ 10) + 1
        let termBC (z : ℤ × ℤ) (b : ℕ) : ℝ :=
          (∑ u ∈ (Finset.Icc (1 : ℕ) (min U_cut ((2 * D₀ - 1) / b))).filter
              (fun u => ¬ Odd u ∨ IsSquare u),
            (chiZ (z.1 * z.2) u : ℝ) *
              (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ))) +
          (∑ q ∈ Finset.Icc (1 : ℕ) ((2 * D₀ - 1) / b),
            ((1 : ℝ) / (q : ℝ)) *
              (∑ u ∈ Finset.Icc
                  (max (U_cut + 1) ((((D₀ + b - 1) / b) + q - 1) / q))
                  (((2 * D₀ - 1) / b) / q),
                (chiZ (z.1 * z.2) u : ℝ) / (u : ℝ)))
        let termD (z : ℤ × ℤ) (b : ℕ) : ℝ :=
          ∑ u ∈ (Finset.Icc (1 : ℕ) (min U_cut ((2 * D₀ - 1) / b))).filter
              (fun u => Odd u ∧ ¬ IsSquare u),
            (chiZ (z.1 * z.2) u : ℝ) *
              (wHar ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b) u / (u : ℝ))
        have hsplit_v :
            (∑ z ∈ Z_sh v,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ B_head z,
                  wBad (z.1 * z.2).natAbs b *
                    (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b),
                      wGood (z.1 * z.2) m))) =
            (∑ z ∈ Z_sh v,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b * termBC z b)) +
            (∑ z ∈ Z_sh v,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b * termD z b)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          refine congrArg _ (Finset.sum_congr rfl fun b hb => ?_)
          rw [← mul_add]
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
          have hG₁ : 1 ≤ (D₀ + b - 1) / b := Nat.div_pos (by have := hD₀; omega) hb1
          rw [sum_wGood_Icc_split (z.1 * z.2) hG₁ U_cut]
          let S_u := Finset.Icc (1 : ℕ) (min U_cut ((2 * D₀ - 1) / b))
          have hpart_u :
              S_u = (S_u.filter (fun u => ¬ Odd u ∨ IsSquare u)) ∪
                (S_u.filter (fun u => Odd u ∧ ¬ IsSquare u)) := by
            ext u; simp only [Finset.mem_union, Finset.mem_filter]
            by_cases ho : Odd u <;> by_cases hs : IsSquare u <;> tauto
          have hdisj_u :
              Disjoint (S_u.filter (fun u => ¬ Odd u ∨ IsSquare u))
                (S_u.filter (fun u => Odd u ∧ ¬ IsSquare u)) := by
            rw [Finset.disjoint_left]; intro u h1 h2
            have ha := (Finset.mem_filter.mp h1).2
            have hb' := (Finset.mem_filter.mp h2).2
            tauto
          dsimp [termBC, termD]
          change wBad (z.1 * z.2).natAbs b * ((∑ u ∈ S_u, _) + _) = _
          rw [hpart_u, Finset.sum_union hdisj_u]
          ring
        have hBC_le :
            (∑ z ∈ Z_sh v,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b * termBC z b)) ≤
            7 * (∑ z ∈ Z_sh v,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨hz_half, _, hz1_hi⟩ := Finset.mem_filter.mp hz
          obtain ⟨_, _, hz1, hz2, hnsq, hz_le, _, hz2_hi⟩ := Finset.mem_filter.mp hz_half
          have hpt_b : ∀ b ∈ B_head z, termBC z b ≤ 7 := by
            intro b hb
            have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
            have hG₁ : 1 ≤ (D₀ + b - 1) / b := Nat.div_pos (by have := hD₀; omega) hb1
            have hG₂_le : (2 * D₀ - 1) / b ≤ 2 * ((D₀ + b - 1) / b) := by
              have hlt : D₀ + b - 1 < ((D₀ + b - 1) / b) * b + b := Nat.lt_div_mul_add hb1
              have h1 : D₀ ≤ ((D₀ + b - 1) / b) * b := by omega
              refine Nat.div_le_of_le_mul ?_
              calc 2 * D₀ - 1 ≤ 2 * D₀ := Nat.sub_le _ _
                _ ≤ 2 * (((D₀ + b - 1) / b) * b) := Nat.mul_le_mul_left 2 h1
                _ = b * (2 * ((D₀ + b - 1) / b)) := by ring
            have hG₂_B4 : (((2 * D₀ - 1) / b : ℕ) : ℝ) ≤ B ^ 4 := by
              have h1 : (2 * D₀ - 1) / b ≤ 2 * D₀ :=
                (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
              exact (show (((2 * D₀ - 1) / b : ℕ) : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) by exact_mod_cast h1).trans
                h2D₀_B4
            have hC := (le_abs_self _).trans
              (pieceC_pointwise_le_six (z.1 * z.2) hG₁ hG₂_le (min U_cut ((2 * D₀ - 1) / b)))
            have hB := (le_abs_self _).trans
              (pieceB_pointwise_le_one hB_large hZ₁ hZ₀ hZ_B hG₂_B4 hz1 hz2 hnsq hz_le hz1_hi hz2_hi
                (G₁ := (D₀ + b - 1) / b))
            dsimp [termBC, U_cut, L] at hC hB ⊢
            linarith
          calc ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b * termBC z b)
              ≤ ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                  (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b * 7) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun b hb =>
                    mul_le_mul_of_nonneg_left (hpt_b b hb) (wBad_nonneg _ _))
                  (div_nonneg zero_le_one (Real.sqrt_nonneg _))
            _ = 7 * (((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                  (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b)) := by
                rw [← Finset.sum_mul]; ring
        have hD_le :
            (∑ z ∈ Z_sh v,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b * termD z b)) ≤
            64 * L ^ 91 + pieceDShellConst * (Z₀ : ℝ) / L ^ 4 :=
          (le_abs_self _).trans (pieceD_shell_le hB_large hZ₁ hZ₁_hi hZ₀ hZ_B hZ_large hD₀)
        rw [hsplit_v]
        exact add_le_add hBC_le hD_le
      have hfull_wBad :
          (∑ z ∈ zHalfSet Z₀,
            ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b)) ≤
          1792 * divisorsPow16Const * (Z₀ : ℝ) := by
        let Z_box := (intBox2 (2 * Z₀)).filter fun z =>
          Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0
        have hsub_z : zHalfSet Z₀ ⊆ Z_box := fun z hz => by
          obtain ⟨hbox, hcop, hz1, hz2, _⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hbox, hcop, hz1, hz2⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_z fun _ _ _ =>
          mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
            (Finset.sum_nonneg fun _ _ => wBad_nonneg _ _)).trans
          (sum_z_b_wBad_full_le Z₀ R_b)
      have hD_total :
          ((K_v + 1 : ℕ) : ℝ) * (64 * L ^ 91 + pieceDShellConst * (Z₀ : ℝ) / L ^ 4) ≤
            (20 + 5 * pieceDShellConst) * (Z₀ : ℝ) := by
        have h1 : ((K_v + 1 : ℕ) : ℝ) * (64 * L ^ 91 + pieceDShellConst * (Z₀ : ℝ) / L ^ 4) ≤
            (5 * L) * (64 * L ^ 91 + pieceDShellConst * (Z₀ : ℝ) / L ^ 4) :=
          mul_le_mul_of_nonneg_right hKv_card
            (add_nonneg (by positivity)
              (div_nonneg (mul_nonneg pieceDShellConst_pos.le (Nat.cast_nonneg Z₀))
                (pow_nonneg hL_pos.le 4)))
        have h320_L92 : 320 * L ^ 92 ≤ 20 * (Z₀ : ℝ) := by
          have : L ^ 92 ≤ L ^ 160 := pow_le_pow_right₀ hL1 (by omega)
          linarith
        have hdiv_L4 : (5 * L) * (pieceDShellConst * (Z₀ : ℝ) / L ^ 4) ≤
            5 * pieceDShellConst * (Z₀ : ℝ) := by
          have hL4_ge_L : L ≤ L ^ 4 := by
            have : L ^ 1 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by omega)
            simpa using this
          calc (5 * L) * (pieceDShellConst * (Z₀ : ℝ) / L ^ 4)
              = (5 * pieceDShellConst * (Z₀ : ℝ)) * (L / L ^ 4) := by ring
            _ ≤ (5 * pieceDShellConst * (Z₀ : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left
                  ((div_le_one (pow_pos hL_pos 4)).mpr hL4_ge_L)
                  (mul_nonneg (mul_nonneg (by norm_num) pieceDShellConst_pos.le)
                    (Nat.cast_nonneg Z₀))
            _ = 5 * pieceDShellConst * (Z₀ : ℝ) := mul_one _
        calc ((K_v + 1 : ℕ) : ℝ) * (64 * L ^ 91 + pieceDShellConst * (Z₀ : ℝ) / L ^ 4)
            ≤ 320 * L ^ 92 + (5 * L) * (pieceDShellConst * (Z₀ : ℝ) / L ^ 4) := by
              refine h1.trans (le_of_eq ?_); ring
          _ ≤ 20 * (Z₀ : ℝ) + 5 * pieceDShellConst * (Z₀ : ℝ) := add_le_add h320_L92 hdiv_L4
          _ = (20 + 5 * pieceDShellConst) * (Z₀ : ℝ) := by ring
      calc (∑ z ∈ zHalfSet Z₀,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ B_head z,
                  wBad (z.1 * z.2).natAbs b *
                    (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b),
                      wGood (z.1 * z.2) m)))
          = ∑ v ∈ Finset.range (K_v + 1), ∑ z ∈ Z_sh v,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ B_head z,
                  wBad (z.1 * z.2).natAbs b *
                    (∑ m ∈ Finset.Icc ((D₀ + b - 1) / b) ((2 * D₀ - 1) / b),
                      wGood (z.1 * z.2) m)) :=
            sum_zHalfSet_eq_sum_shells Z₀ _
        _ ≤ ∑ v ∈ Finset.range (K_v + 1),
              (7 * (∑ z ∈ Z_sh v,
                    ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                      (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b)) +
              (64 * L ^ 91 + pieceDShellConst * (Z₀ : ℝ) / L ^ 4)) :=
            Finset.sum_le_sum hshell_bound
        _ = 7 * (∑ z ∈ zHalfSet Z₀,
                  ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                    (∑ b ∈ B_head z, wBad (z.1 * z.2).natAbs b)) +
              ((K_v + 1 : ℕ) : ℝ) * (64 * L ^ 91 + pieceDShellConst * (Z₀ : ℝ) / L ^ 4) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
              Finset.card_range, ← sum_zHalfSet_eq_sum_shells Z₀]
        _ ≤ 7 * (1792 * divisorsPow16Const * (Z₀ : ℝ)) +
              (20 + 5 * pieceDShellConst) * (Z₀ : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hfull_wBad (by norm_num)) hD_total
        _ = (12544 * divisorsPow16Const + 20 + 5 * pieceDShellConst) * (Z₀ : ℝ) := by ring
    -- Combine main + boundary
    have hmain_z :
        (∑ z ∈ zHalfSet Z₀,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ d ∈ Finset.Ico D₀ (2 * D₀),
              wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) d) *
                wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) d))) ≤
        (20 * wBadTailConst + 12544 * divisorsPow16Const + 20 + 5 * pieceDShellConst) *
          (Z₀ : ℝ) := by
      calc _ ≤ 20 * wBadTailConst * (Z₀ : ℝ) +
              (12544 * divisorsPow16Const + 20 + 5 * pieceDShellConst) * (Z₀ : ℝ) :=
            hsplit_main.trans (add_le_add hpieceA hpieceBCD)
        _ = _ := by ring
    have hmain_term :
        (768 * Λ * (E₀ : ℝ) * (A₀ : ℝ)) *
          (∑ z ∈ zHalfSet Z₀,
            ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              (∑ d ∈ Finset.Ico D₀ (2 * D₀),
                wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) d) *
                  wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) d))) ≤
        s5QuadMainConst * (1 + Real.log U_arg) * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) := by
      have hEA_nn : 0 ≤ (E₀ : ℝ) * (A₀ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hsum_nn : 0 ≤ ∑ z ∈ zHalfSet Z₀,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ d ∈ Finset.Ico D₀ (2 * D₀),
              wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) d) *
                wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) d)) :=
        Finset.sum_nonneg fun _ _ =>
          mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
            (Finset.sum_nonneg fun d _ =>
              mul_nonneg (wBad_nonneg _ _) (wGood_nonneg _ (eGood_pos _ d)))
      calc (768 * Λ * (E₀ : ℝ) * (A₀ : ℝ)) * _
          ≤ (768 * (9 * (1 + Real.log U_arg)) * (E₀ : ℝ) * (A₀ : ℝ)) *
              ((20 * wBadTailConst + 12544 * divisorsPow16Const + 20 + 5 * pieceDShellConst) *
                (Z₀ : ℝ)) := by
            have h1 : 768 * Λ * (E₀ : ℝ) * (A₀ : ℝ) ≤
                768 * (9 * (1 + Real.log U_arg)) * (E₀ : ℝ) * (A₀ : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hΛ_le (by norm_num))
                  (Nat.cast_nonneg E₀))
                (Nat.cast_nonneg A₀)
            exact mul_le_mul h1 hmain_z hsum_nn
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
                (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        _ = s5QuadMainConst * (1 + Real.log U_arg) * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) := by
            unfold s5QuadMainConst; ring
    exact hstep1.trans (add_le_add hmain_term hbd_bound)

/-- Explicit positive constant for the combined dyadic `(z, x, d)` count `card_s5Triples_dyadic_le`. -/
private def s5DyadicConst : ℝ :=
  max s5QuadMainConst 13824

private lemma s5DyadicConst_pos : 0 < s5DyadicConst :=
  lt_of_lt_of_le s5QuadMainConst_pos (le_max_left _ _)

/-- **Combined bilinear `(z, x, d)` dyadic hyperbola count**:
    switching at `Z₀ ≤ X₀` (`card_s5Triples_le_quad_x`) vs. `X₀ < Z₀`
    (`card_s5Triples_le_linear_z`) eliminates all spurious divisor-power factors on `z` and puts
    `((min X₀ Z₀ : ℕ) : ℝ) ^ 2` in the boundary term! -/
private theorem card_s5Triples_dyadic_le {B : ℝ} (hB_large : Real.exp 32 ≤ B)
    {X₀ Z₀ E₀ A₀ : ℕ} (hX₀ : 1 ≤ X₀) (hZ₀ : 1 ≤ Z₀) (hE₀ : 1 ≤ E₀) (hA₀ : 1 ≤ A₀)
    (hX_B : (X₀ : ℝ) ≤ 2 * B) (hZ_B : (Z₀ : ℝ) ≤ 2 * B)
    (hZ_large : 16 * (Real.log B) ^ 160 ≤ (Z₀ : ℝ)) :
    ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) ≤
      s5DyadicConst *
        (1 + Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1)) *
        (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
      51840 * (Real.log B) ^ 2 * ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ) := by
  have hlogU_nn :
      0 ≤ Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1) :=
    Real.log_nonneg (le_max_right _ _)
  have hL_ge32 : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  by_cases hZX : Z₀ ≤ X₀
  · have hmin : min X₀ Z₀ = Z₀ := Nat.min_eq_right hZX
    rw [hmin]
    refine (card_s5Triples_le_quad_x hB_large hX₀ hZ₀ hE₀ hA₀ hX_B hZ_B hZ_large).trans ?_
    refine add_le_add ?_ le_rfl
    have hc : s5QuadMainConst ≤ s5DyadicConst := le_max_left _ _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (by linarith))
          (Nat.cast_nonneg E₀))
        (Nat.cast_nonneg A₀))
      (Nat.cast_nonneg Z₀)
  · have hZX : X₀ < Z₀ := Nat.lt_of_not_le hZX
    have hmin : min X₀ Z₀ = X₀ := Nat.min_eq_left hZX.le
    rw [hmin]
    refine (card_s5Triples_le_linear_z hX₀ hZ₀ hE₀ hA₀).trans ?_
    refine add_le_add ?_ ?_
    · have hc : (13824 : ℝ) ≤
          s5DyadicConst *
            (1 + Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1)) := by
        calc (13824 : ℝ) = 13824 * 1 := (mul_one _).symm
          _ ≤ s5DyadicConst *
                (1 + Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1)) :=
              mul_le_mul (le_max_right _ _) (by linarith) zero_le_one s5DyadicConst_pos.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg E₀))
          (Nat.cast_nonneg A₀))
        (Nat.cast_nonneg Z₀)
    · rw [Nat.cast_min]
      have hL2 : (288 : ℝ) ≤ 51840 * (Real.log B) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hL2 (sq_nonneg _))
        (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))


/-! ## Section 3d: 2-Regime `(Z₀, A₀)` Summation & Folded `(X₀, Y₀, E₀)` Shell Bound -/

lemma natAbs_F1Int_le_two_mul (x y : ℤ × ℤ) :
    (F1Int x y).natAbs ≤ 2 * (MaxNorm2 x * MaxNorm2 y) := by
  calc (F1Int x y).natAbs
      = (x.1 * y.2 + -(x.2 * y.1)).natAbs := by unfold F1Int; ring_nf
    _ ≤ (x.1 * y.2).natAbs + (-(x.2 * y.1)).natAbs := Int.natAbs_add_le _ _
    _ = x.1.natAbs * y.2.natAbs + x.2.natAbs * y.1.natAbs := by simp [Int.natAbs_mul]
    _ ≤ MaxNorm2 x * MaxNorm2 y + MaxNorm2 x * MaxNorm2 y :=
        Nat.add_le_add
          (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
          (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))
    _ = 2 * (MaxNorm2 x * MaxNorm2 y) := by ring

lemma gcd_and_F1Int_le_two_chartHeightNat {x y z : ℤ × ℤ}
    (hz : IsCanon2 z) (hF1 : F1Int x y ≠ 0) :
    1 ≤ Int.gcd (F1Int x y) (F2Int x y z) ∧
    Int.gcd (F1Int x y) (F2Int x y z) ≤ (F1Int x y).natAbs ∧
    (F1Int x y).natAbs ≤ 2 * chartHeightNat x y z := by
  have hF1_pos : 0 < (F1Int x y).natAbs := Int.natAbs_pos.mpr hF1
  have hdvd : Int.gcd (F1Int x y) (F2Int x y z) ∣ (F1Int x y).natAbs := Nat.gcd_dvd_left _ _
  have he_pos : 1 ≤ Int.gcd (F1Int x y) (F2Int x y z) := Nat.pos_of_dvd_of_pos hdvd hF1_pos
  have he_le : Int.gcd (F1Int x y) (F2Int x y z) ≤ (F1Int x y).natAbs :=
    Nat.le_of_dvd hF1_pos hdvd
  have hz1 : 1 ≤ (MaxNorm2 z) ^ 2 := Nat.one_le_pow 2 _ hz.maxNorm2_pos
  have hXY : MaxNorm2 x * MaxNorm2 y ≤ chartHeightNat x y z := by
    calc MaxNorm2 x * MaxNorm2 y
        = (MaxNorm2 x * MaxNorm2 y) * 1 := (mul_one _).symm
      _ ≤ (MaxNorm2 x * MaxNorm2 y) * (MaxNorm2 z) ^ 2 := Nat.mul_le_mul_left _ hz1
      _ ≤ chartHeightNat x y z := prod_maxNorm2_le_chartHeightNat hF1
  exact ⟨he_pos, he_le, (natAbs_F1Int_le_two_mul x y).trans (Nat.mul_le_mul_left 2 hXY)⟩

private lemma one_add_log_le_two_sqrt {u : ℝ} (hu : 1 ≤ u) :
    1 + Real.log u ≤ 2 * Real.sqrt u := by
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hu)
  have hu_eq : u = (Real.sqrt u) ^ 2 := (Real.sq_sqrt (le_trans zero_le_one hu)).symm
  have hlog : Real.log u ≤ 2 * (Real.sqrt u - 1) := by
    rw [hu_eq, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos hsu_pos
    norm_num; linarith
  linarith

private lemma sum_sqrt_pow_two_le_of_le {K : ℕ} {M : ℝ} (_hM : 0 ≤ M) :
    (∑ j ∈ (Finset.range (K + 1)).filter (fun j => (2 : ℝ) ^ j ≤ M),
      Real.sqrt ((2 : ℝ) ^ j)) ≤ 4 * Real.sqrt M := by
  set F := (Finset.range (K + 1)).filter (fun j => (2 : ℝ) ^ j ≤ M)
  have h4_le_3s2 : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
    have hsq : ((4 : ℝ)) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)] at h
    exact h
  have hind : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1), Real.sqrt ((2 : ℝ) ^ j)) ≤
        4 * Real.sqrt ((2 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hsplit : Real.sqrt ((2 : ℝ) ^ (n + 1)) =
          Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ n) := by
        rw [pow_succ', Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsplit]
      have hsn : 0 ≤ Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_nonneg _
      nlinarith
  by_cases hne : F.Nonempty
  · let m := F.max' hne
    have hm_le : (2 : ℝ) ^ m ≤ M := (Finset.mem_filter.mp (Finset.max'_mem F hne)).2
    have hsub : F ⊆ Finset.range (m + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' F j hj))
    calc (∑ j ∈ F, Real.sqrt ((2 : ℝ) ^ j))
        ≤ ∑ j ∈ Finset.range (m + 1), Real.sqrt ((2 : ℝ) ^ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.sqrt_nonneg _)
      _ ≤ 4 * Real.sqrt ((2 : ℝ) ^ m) := hind m
      _ ≤ 4 * Real.sqrt M := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm_le) (by norm_num)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

private lemma sum_inv_pow_two_ge_le {K : ℕ} {S : ℝ} (_hS : 0 ≤ S) :
    S * (∑ k ∈ (Finset.range (K + 1)).filter (fun k => S ≤ (2 : ℝ) ^ k),
      (1 : ℝ) / (2 : ℝ) ^ k) ≤ 2 := by
  set F := (Finset.range (K + 1)).filter (fun k => S ≤ (2 : ℝ) ^ k)
  have hgeom : ∀ n : ℕ, (∑ d ∈ Finset.range (n + 1), ((1 / 2 : ℝ)) ^ d) ≤ 2 := by
    intro n
    have hid : ∀ m : ℕ, (∑ d ∈ Finset.range (m + 1), ((1 / 2 : ℝ)) ^ d) =
        2 - 2 * ((1 / 2 : ℝ)) ^ (m + 1) := by
      intro m
      induction m with
      | zero => norm_num
      | succ t ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hid n]
    have : 0 ≤ 2 * ((1 / 2 : ℝ)) ^ (n + 1) := by positivity
    linarith
  by_cases hne : F.Nonempty
  · let k₀ := F.min' hne
    have hk₀_ge : S ≤ (2 : ℝ) ^ k₀ := (Finset.mem_filter.mp (Finset.min'_mem F hne)).2
    let φ : ℕ → ℕ := fun k => k - k₀
    have hinj : ∀ k₁ ∈ F, ∀ k₂ ∈ F, φ k₁ = φ k₂ → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₀ ≤ k₁ := Finset.min'_le F k₁ hk₁
      have h2 : k₀ ≤ k₂ := Finset.min'_le F k₂ hk₂
      dsimp [φ] at heq; omega
    have hsub : F.image φ ⊆ Finset.range (K + 1) := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      have hk_lt : k < K + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (by dsimp [φ]; omega)
    have hsum_F :
        (∑ k ∈ F, (1 : ℝ) / (2 : ℝ) ^ k) ≤ ((1 : ℝ) / (2 : ℝ) ^ k₀) * 2 := by
      have hpt : ∀ k ∈ F, (1 : ℝ) / (2 : ℝ) ^ k =
          ((1 : ℝ) / (2 : ℝ) ^ k₀) * ((1 / 2 : ℝ)) ^ (φ k) := by
        intro k hk
        have hle : k₀ ≤ k := Finset.min'_le F k hk
        have hk_eq : k = k₀ + (k - k₀) := (Nat.add_sub_of_le hle).symm
        dsimp [φ]
        conv_lhs => rw [hk_eq]
        rw [pow_add, one_div_pow]
        field_simp
      calc (∑ k ∈ F, (1 : ℝ) / (2 : ℝ) ^ k)
          = ((1 : ℝ) / (2 : ℝ) ^ k₀) * (∑ k ∈ F, ((1 / 2 : ℝ)) ^ (φ k)) := by
            rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
        _ = ((1 : ℝ) / (2 : ℝ) ^ k₀) * (∑ d ∈ F.image φ, ((1 / 2 : ℝ)) ^ d) := by
            rw [Finset.sum_image hinj]
        _ ≤ ((1 : ℝ) / (2 : ℝ) ^ k₀) * (∑ d ∈ Finset.range (K + 1), ((1 / 2 : ℝ)) ^ d) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
              (by positivity)
        _ ≤ ((1 : ℝ) / (2 : ℝ) ^ k₀) * 2 :=
            mul_le_mul_of_nonneg_left (hgeom K) (by positivity)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k₀ := by positivity
    calc S * (∑ k ∈ F, (1 : ℝ) / (2 : ℝ) ^ k)
        ≤ ((2 : ℝ) ^ k₀) * (((1 : ℝ) / (2 : ℝ) ^ k₀) * 2) :=
          mul_le_mul hk₀_ge hsum_F
            (Finset.sum_nonneg fun _ _ => by positivity) h2k_pos.le
      _ = 2 := by rw [← mul_assoc, mul_one_div_cancel h2k_pos.ne', one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
    norm_num

private lemma card_dyadic_ratio_filter_le (K : ℕ) {A R : ℝ} (hA : 0 < A) (hR : 1 ≤ R) :
    (((Finset.range (K + 1)).filter
        (fun m => A ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ A * R)).card : ℝ) ≤
      2 * Real.log R + 1 := by
  set F := (Finset.range (K + 1)).filter (fun m => A ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ A * R)
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR
  by_cases hne : F.Nonempty
  · let m₀ := F.min' hne
    let m₁ := F.max' hne
    have hm₀ : A ≤ (2 : ℝ) ^ m₀ := (Finset.mem_filter.mp (Finset.min'_mem F hne)).2.1
    have hm₁ : (2 : ℝ) ^ m₁ ≤ A * R := (Finset.mem_filter.mp (Finset.max'_mem F hne)).2.2
    have hm₀_le_m₁ : m₀ ≤ m₁ := Finset.min'_le F m₁ (Finset.max'_mem F hne)
    have hsub : F ⊆ Finset.Icc m₀ m₁ := fun m hm =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le F m hm, Finset.le_max' F m hm⟩
    have hcard_nat : F.card ≤ (m₁ - m₀) + 1 := by
      calc F.card ≤ (Finset.Icc m₀ m₁).card := Finset.card_le_card hsub
        _ = m₁ + 1 - m₀ := Nat.card_Icc m₀ m₁
        _ = (m₁ - m₀) + 1 := by omega
    let d := m₁ - m₀
    have h2d_le_R : (2 : ℝ) ^ d ≤ R := by
      have hmul : ((2 : ℝ) ^ d) * A ≤ R * A := by
        calc ((2 : ℝ) ^ d) * A
            ≤ ((2 : ℝ) ^ d) * ((2 : ℝ) ^ m₀) :=
              mul_le_mul_of_nonneg_left hm₀ (by positivity)
          _ = (2 : ℝ) ^ (d + m₀) := (pow_add (2 : ℝ) d m₀).symm
          _ = (2 : ℝ) ^ m₁ := by rw [Nat.sub_add_cancel hm₀_le_m₁]
          _ ≤ A * R := hm₁
          _ = R * A := mul_comm _ _
      exact le_of_mul_le_mul_right hmul hA
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h; linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    have hexp_d : Real.exp ((d : ℝ) * (1 / 2 : ℝ)) ≤ Real.exp (Real.log R) := by
      rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one hR)]
      exact (pow_le_pow_left₀ (Real.exp_nonneg _) hexp_half d).trans h2d_le_R
    have hd_le : (d : ℝ) ≤ 2 * Real.log R := by
      have := Real.exp_le_exp.mp hexp_d; linarith
    have hc : (F.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hcard_nat
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith

/-- Folded large-`Z` open triples in a fixed dyadic `(X₀, Y₀, E₀)` shell. -/
private def foldedShellXYE (B : ℝ) (X₀ Y₀ E₀ : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  (openTriplesFinset B).filter fun t =>
    MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
    Z_cut B < MaxNorm2 t.2.2 ∧
    X₀ ≤ MaxNorm2 t.1 ∧ MaxNorm2 t.1 < 2 * X₀ ∧
    Y₀ ≤ MaxNorm2 t.2.1 ∧ MaxNorm2 t.2.1 < 2 * Y₀ ∧
    E₀ ≤ Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) ∧
    Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) < 2 * E₀

private def foldedShellXYEConst : ℝ :=
  142848 * s5DyadicConst + 15552000

private lemma foldedShellXYEConst_pos : 0 < foldedShellXYEConst := by
  unfold foldedShellXYEConst
  have := s5DyadicConst_pos
  positivity

/-- **Exact 2-regime `(Z₀, A₀)` summation theorem**:
    every single `(X₀, Y₀, E₀)` dyadic shell of folded large-`Z` open triples has cardinality
    `O(B)` with **zero logarithmic loss**! -/
private theorem card_folded_shell_XYE_le {B : ℝ} (hB_large : Real.exp 32 ≤ B)
    {X₀ Y₀ E₀ : ℕ} (hX₀ : 1 ≤ X₀) (hY₀ : 1 ≤ Y₀) (hE₀ : 1 ≤ E₀)
    (hX_B : (X₀ : ℝ) ≤ 2 * B) :
    ((foldedShellXYE B X₀ Y₀ E₀).card : ℝ) ≤ foldedShellXYEConst * B := by
  have hs5_pos : 0 < s5DyadicConst := s5DyadicConst_pos
  let L := Real.log B
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have hL_pos : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  let B_nat : ℕ := Nat.floor B
  have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hBnat_pos : 1 ≤ B_nat := Nat.floor_pos.mpr (by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith)
  let K_Z : ℕ := Nat.log 2 B_nat
  let K_A : ℕ := Nat.log 2 (2 * B_nat)
  let Sh5 (k j : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
    (foldedShellXYE B X₀ Y₀ E₀).filter fun t =>
      2 ^ k ≤ MaxNorm2 t.2.2 ∧ MaxNorm2 t.2.2 < 2 * 2 ^ k ∧
      2 ^ j ≤ (sQuad t.2.2 t.1).natAbs / Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) ∧
      (sQuad t.2.2 t.1).natAbs / Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) < 2 * 2 ^ j
  let KJ_all : Finset (ℕ × ℕ) := (Finset.range (K_Z + 1)) ×ˢ (Finset.range (K_A + 1))
  have hcov : foldedShellXYE B X₀ Y₀ E₀ ⊆ KJ_all.biUnion (fun kj => Sh5 kj.1 kj.2) := by
    intro t ht
    obtain ⟨ht_op, _, _, _, _, _, _, _, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨hx, hy, hz, hF1, hnsq⟩, hH_r⟩ := mem_openTriplesFinset_iff.mp ht_op
    have hH : chartHeightNat t.1 t.2.1 t.2.2 ≤ B_nat := Nat.le_floor hH_r
    have hz_pos : 1 ≤ MaxNorm2 t.2.2 := hz.maxNorm2_pos
    have hz_le_B : MaxNorm2 t.2.2 ≤ B_nat := by
      have hp := prod_maxNorm2_le_chartHeightNat (x := t.1) (y := t.2.1) (z := t.2.2) hF1
      have h1 : MaxNorm2 t.2.2 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by
        have hx1 := hx.maxNorm2_pos; have hy1 := hy.maxNorm2_pos
        calc MaxNorm2 t.2.2 = 1 * 1 * (1 * MaxNorm2 t.2.2) := by ring
          _ ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2 * MaxNorm2 t.2.2) :=
              Nat.mul_le_mul (Nat.mul_le_mul hx1 hy1) (Nat.mul_le_mul hz_pos le_rfl)
          _ = MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by ring
      exact h1.trans (hp.trans hH)
    let e := Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
    let a' := (sQuad t.2.2 t.1).natAbs / e
    have he_dvd : e ∣ (sQuad t.2.2 t.1).natAbs := by
      have hgcd := gcd_F1Int_F2Int_eq_sQuad_left (z := t.2.2) hx.1 hy.1
      change e = Int.gcd (F1Int t.1 t.2.1) (sQuad t.2.2 t.1) at hgcd
      rw [hgcd]; exact Nat.gcd_dvd_right _ _
    have hsx : sQuad t.2.2 t.1 ≠ 0 := sQuad_ne_zero_of_not_isSquare hx.ne_zero hnsq
    have ha'_pos : 1 ≤ a' :=
      Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hsx) he_dvd)
        (gcd_and_F1Int_le_two_chartHeightNat hz hF1).1
    have ha'_le : a' ≤ 2 * B_nat := by
      have hbez := sQuad_div_gcd_mul_sq_maxNorm2_right_le (z := t.2.2) hx.1 hy.1 hF1
      change a' * (MaxNorm2 t.2.1) ^ 2 * MaxNorm2 t.2.2 ≤ 2 * chartHeightNat t.1 t.2.1 t.2.2 at hbez
      have hy2_pos : 1 ≤ (MaxNorm2 t.2.1) ^ 2 * MaxNorm2 t.2.2 :=
        Nat.mul_pos (Nat.one_le_pow 2 _ hy.maxNorm2_pos) hz_pos
      calc a' = a' * 1 := (mul_one _).symm
        _ ≤ a' * ((MaxNorm2 t.2.1) ^ 2 * MaxNorm2 t.2.2) := Nat.mul_le_mul_left a' hy2_pos
        _ = a' * (MaxNorm2 t.2.1) ^ 2 * MaxNorm2 t.2.2 := by ring
        _ ≤ 2 * chartHeightNat t.1 t.2.1 t.2.2 := hbez
        _ ≤ 2 * B_nat := Nat.mul_le_mul_left 2 hH
    let k := Nat.log 2 (MaxNorm2 t.2.2)
    let j := Nat.log 2 a'
    have hk_hi : MaxNorm2 t.2.2 < 2 * 2 ^ k := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (MaxNorm2 t.2.2)
      rwa [pow_succ, mul_comm] at this
    have hj_hi : a' < 2 * 2 ^ j := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a'
      rwa [pow_succ, mul_comm] at this
    exact Finset.mem_biUnion.mpr ⟨(k, j),
      Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hz_le_B)),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) ha'_le))⟩,
      Finset.mem_filter.mpr ⟨ht, Nat.pow_log_le_self 2 (by omega), hk_hi,
        Nat.pow_log_le_self 2 (by omega), hj_hi⟩⟩
  have hKZ_le : ((K_Z + 1 : ℕ) : ℝ) ≤ 5 * L := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    have hexp_K : Real.exp ((K_Z : ℝ) * (1 / 2 : ℝ)) ≤ Real.exp L := by
      rw [Real.exp_nat_mul, Real.exp_log hB_pos]
      have hk2 : (2 : ℝ) ^ K_Z ≤ (B_nat : ℝ) := by
        have hnat := Nat.pow_log_le_self 2 (by omega : B_nat ≠ 0)
        have hc : ((2 ^ K_Z : ℕ) : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hnat
        push_cast at hc; exact hc
      exact (pow_le_pow_left₀ (Real.exp_nonneg _) hexp_half K_Z).trans (hk2.trans hBnat_le)
    have := Real.exp_le_exp.mp hexp_K
    push_cast; linarith
  have hKA_le : ((K_A + 1 : ℕ) : ℝ) ≤ 5 * L := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    have hexp_K : Real.exp ((K_A : ℝ) * (1 / 2 : ℝ)) ≤ Real.exp (2 * L) := by
      rw [Real.exp_nat_mul]
      calc (Real.exp (1 / 2 : ℝ)) ^ K_A
          ≤ (2 : ℝ) ^ K_A := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_half K_A
        _ ≤ ((2 * B_nat : ℕ) : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        _ ≤ 2 * B := by push_cast; linarith
        _ ≤ B * B := mul_le_mul_of_nonneg_right (by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
            rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith) hB_pos.le
        _ = Real.exp (2 * L) := by dsimp [L]; rw [two_mul, Real.exp_add, Real.exp_log hB_pos]
    have := Real.exp_le_exp.mp hexp_K
    push_cast; linarith
  -- Per-(k, j) bound: main term + 622080 * B / L^78, nonzero only when valid
  let A_star : ℝ := ((E₀ : ℝ) * B) / ((X₀ : ℝ) ^ 2 * (Y₀ : ℝ) ^ 2)
  have hAstar_nn : 0 ≤ A_star := by dsimp [A_star]; positivity
  let mainTerm (k j : ℕ) : ℝ :=
    if ((2 : ℝ) ^ j ≤ (16 * (X₀ : ℝ) ^ 2 * (2 : ℝ) ^ k) / (E₀ : ℝ) ∧
        (2 : ℝ) ^ j ≤ (2 * B) / ((Y₀ : ℝ) ^ 2 * (2 : ℝ) ^ k)) then
      (12 * s5DyadicConst * (X₀ : ℝ) / Real.sqrt (E₀ : ℝ)) *
        Real.sqrt ((2 : ℝ) ^ k) * (E₀ : ℝ) * (2 : ℝ) ^ k *
        Real.sqrt ((2 : ℝ) ^ j) *
        min ((48 / (E₀ : ℝ)) * (Y₀ : ℝ) ^ 2)
            ((12 * B) / ((X₀ : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2))
    else 0
  have hkj_bound : ∀ kj ∈ KJ_all,
      ((Sh5 kj.1 kj.2).card : ℝ) ≤ mainTerm kj.1 kj.2 + 622080 * B / L ^ 78 := by
    intro ⟨k, j⟩ hkj
    let Z₀ : ℕ := 2 ^ k
    let A₀ : ℕ := 2 ^ j
    have hZ₀ : 1 ≤ Z₀ := Nat.one_le_pow k 2 (by norm_num)
    have hA₀ : 1 ≤ A₀ := Nat.one_le_pow j 2 (by norm_num)
    have hZ_B : (Z₀ : ℝ) ≤ 2 * B := by
      have hk_le : k ≤ K_Z := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hkj).1)
      have h1 : Z₀ ≤ B_nat :=
        (Nat.pow_le_pow_right (by norm_num) hk_le).trans (Nat.pow_log_le_self 2 (by omega))
      linarith [show (Z₀ : ℝ) ≤ (B_nat : ℝ) by exact_mod_cast h1]
    by_cases hne : (Sh5 k j).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      obtain ⟨ht₀_sh, hz₀_lo, hz₀_hi, ha₀_lo, _⟩ := Finset.mem_filter.mp ht₀
      obtain ⟨ht₀_op, _, hz₀_cut, _, _, hy₀_lo, _, _, _⟩ := Finset.mem_filter.mp ht₀_sh
      obtain ⟨⟨hx₀, hy₀, _, hF1₀, _⟩, hH₀_r⟩ := mem_openTriplesFinset_iff.mp ht₀_op
      have hH₀ : chartHeightNat t₀.1 t₀.2.1 t₀.2.2 ≤ B_nat := Nat.le_floor hH₀_r
      have hZ_large : 16 * L ^ 160 ≤ (Z₀ : ℝ) := by
        have hnat : Z_cut B + 1 ≤ 2 * Z₀ := by omega
        have hfl : 32 * L ^ 160 < (Z_cut B : ℝ) + 1 := Nat.lt_floor_add_one _
        have hc : (Z_cut B : ℝ) + 1 ≤ 2 * (Z₀ : ℝ) := by exact_mod_cast hnat
        linarith
      have hA_bez : A₀ * Y₀ ^ 2 * Z₀ ≤ 2 * B_nat := by
        have hb := sQuad_div_gcd_mul_sq_maxNorm2_right_le (z := t₀.2.2) hx₀.1 hy₀.1 hF1₀
        calc A₀ * Y₀ ^ 2 * Z₀
            ≤ ((sQuad t₀.2.2 t₀.1).natAbs /
                Int.gcd (F1Int t₀.1 t₀.2.1) (F2Int t₀.1 t₀.2.1 t₀.2.2)) *
              (MaxNorm2 t₀.2.1) ^ 2 * MaxNorm2 t₀.2.2 :=
              Nat.mul_le_mul (Nat.mul_le_mul ha₀_lo (Nat.pow_le_pow_left hy₀_lo 2)) hz₀_lo
          _ ≤ 2 * chartHeightNat t₀.1 t₀.2.1 t₀.2.2 := hb
          _ ≤ 2 * B_nat := Nat.mul_le_mul_left 2 hH₀
      -- Fibration Sh5 k j -> s5Triples X₀ Z₀ E₀ A₀ with y-fiber
      let Y_fib (s : (ℤ × ℤ) × (ℤ × ℤ) × ℕ) : Finset (ℤ × ℤ) :=
        (yFiberFoldedDiv s.1 s.2.1 B_nat s.2.2).filter
          (fun y => Y₀ ≤ MaxNorm2 y ∧ MaxNorm2 y < 2 * Y₀)
      have hfib_sub :
          Sh5 k j ⊆ (s5Triples X₀ Z₀ E₀ A₀).biUnion
            (fun s => (Y_fib s).image (fun y => (s.1, (y, s.2.1)))) := by
        intro t ht
        obtain ⟨ht_sh, hz_lo, hz_hi, ha_lo, ha_hi⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht_op, hxy_le, _, hx_lo, hx_hi, hy_lo, hy_hi, he_lo, he_hi⟩ :=
          Finset.mem_filter.mp ht_sh
        obtain ⟨⟨hx, hy, hz, hF1, hnsq⟩, hH_r⟩ := mem_openTriplesFinset_iff.mp ht_op
        have hH : chartHeightNat t.1 t.2.1 t.2.2 ≤ B_nat := Nat.le_floor hH_r
        let e := Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
        have he_dvd : e ∣ (sQuad t.2.2 t.1).natAbs := by
          have hgcd := gcd_F1Int_F2Int_eq_sQuad_left (z := t.2.2) hx.1 hy.1
          change e = Int.gcd (F1Int t.1 t.2.1) (sQuad t.2.2 t.1) at hgcd
          rw [hgcd]; exact Nat.gcd_dvd_right _ _
        have hx_box : t.1 ∈ intBox2 (2 * X₀) := mem_intBox2_iff.mpr hx_hi.le
        have hz_box : t.2.2 ∈ intBox2 (2 * Z₀) := mem_intBox2_iff.mpr hz_hi.le
        have hy_box : t.2.1 ∈ intBox2 B_nat := by
          refine mem_intBox2_iff.mpr ?_
          have hp := prod_maxNorm2_le_chartHeightNat (x := t.1) (y := t.2.1) (z := t.2.2) hF1
          have h1 : MaxNorm2 t.2.1 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by
            calc MaxNorm2 t.2.1 = (1 * MaxNorm2 t.2.1) * 1 := by ring
              _ ≤ (MaxNorm2 t.1 * MaxNorm2 t.2.1) * (MaxNorm2 t.2.2) ^ 2 :=
                  Nat.mul_le_mul (Nat.mul_le_mul hx.maxNorm2_pos le_rfl)
                    (Nat.one_le_pow 2 _ hz.maxNorm2_pos)
          exact h1.trans (hp.trans hH)
        have hs5_mem : (t.1, (t.2.2, e)) ∈ s5Triples X₀ Z₀ E₀ A₀ :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hx_box, hx, hx_lo, hx_hi⟩,
               Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hz_box, hz, hnsq, hz_lo, hz_hi⟩,
                 Finset.mem_Ico.mpr ⟨he_lo, he_hi⟩⟩⟩,
             he_dvd, ha_lo, ha_hi⟩
        have hy_mem : t.2.1 ∈ Y_fib (t.1, (t.2.2, e)) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hy_box, hy, hxy_le, hF1, rfl, hH⟩, hy_lo, hy_hi⟩
        exact Finset.mem_biUnion.mpr ⟨(t.1, (t.2.2, e)), hs5_mem,
          Finset.mem_image.mpr ⟨t.2.1, hy_mem, by cases t with | mk x yz => cases yz; rfl⟩⟩
      let M_y : ℝ := min ((48 / (E₀ : ℝ)) * (Y₀ : ℝ) ^ 2)
        ((12 * B) / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2))
      have hMy_nn : 0 ≤ M_y := le_min (by positivity) (by positivity)
      have hfib_card : ∀ s ∈ s5Triples X₀ Z₀ E₀ A₀, ((Y_fib s).card : ℝ) ≤ M_y := by
        intro s hs
        obtain ⟨hs_prod, he_dvd, _, _⟩ := Finset.mem_filter.mp hs
        have hx_f := (Finset.mem_product.mp hs_prod).1
        have hz_f := (Finset.mem_product.mp (Finset.mem_product.mp hs_prod).2).1
        have he_ico := (Finset.mem_product.mp (Finset.mem_product.mp hs_prod).2).2
        obtain ⟨_, hx_can, hx_lo, _⟩ := Finset.mem_filter.mp hx_f
        obtain ⟨_, hz_can, hnsq, hz_lo, _⟩ := Finset.mem_filter.mp hz_f
        have he_lo : E₀ ≤ s.2.2 := (Finset.mem_Ico.mp he_ico).1
        have hsx : sQuad s.2.1 s.1 ≠ 0 := sQuad_ne_zero_of_not_isSquare hx_can.ne_zero hnsq
        obtain ⟨hb1, hb2, _⟩ := card_yFiberFoldedDiv_dyadic_le hx_can hz_can hsx he_dvd hY₀
          (B_nat := B_nat)
        refine le_min ?_ ?_
        · refine hb1.trans ?_
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hE₀)
              (by exact_mod_cast he_lo))
            (sq_nonneg _)
        · refine hb2.trans ?_
          have hnum : 12 * (B_nat : ℝ) ≤ 12 * B := by linarith
          have hden : (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2 ≤
              (MaxNorm2 s.1 : ℝ) ^ 2 * (MaxNorm2 s.2.1 : ℝ) ^ 2 :=
            mul_le_mul
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hx_lo) 2)
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hz_lo) 2)
              (sq_nonneg _) (sq_nonneg _)
          have hden_pos : 0 < (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2 := by positivity
          exact (div_le_div_of_nonneg_right hnum (le_trans hden_pos.le hden)).trans
            (div_le_div_of_nonneg_left (by positivity) hden_pos hden)
      have hcard_prod :
          ((Sh5 k j).card : ℝ) ≤ ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) * M_y := by
        have hnat : (Sh5 k j).card ≤ ∑ s ∈ s5Triples X₀ Z₀ E₀ A₀, (Y_fib s).card :=
          (Finset.card_le_card hfib_sub).trans
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
        calc ((Sh5 k j).card : ℝ)
            ≤ ∑ s ∈ s5Triples X₀ Z₀ E₀ A₀, ((Y_fib s).card : ℝ) := by exact_mod_cast hnat
          _ ≤ ∑ _s ∈ s5Triples X₀ Z₀ E₀ A₀, M_y := Finset.sum_le_sum hfib_card
          _ = ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) * M_y := by
              rw [Finset.sum_const, nsmul_eq_mul]
      -- Note Sh5 k j nonempty implies s5Triples X₀ Z₀ E₀ A₀ nonempty, so E₀ * A₀ ≤ 16 * X₀^2 * Z₀!
      have hEA_le : E₀ * A₀ ≤ 16 * X₀ ^ 2 * Z₀ := by
        by_contra hgt
        have hemp := s5Triples_eq_empty_of_gt (Nat.lt_of_not_le hgt)
        rw [hemp, Finset.biUnion_empty, Finset.subset_empty] at hfib_sub
        rw [hfib_sub] at ht₀; simp at ht₀
      have hcond :
          (2 : ℝ) ^ j ≤ (16 * (X₀ : ℝ) ^ 2 * (2 : ℝ) ^ k) / (E₀ : ℝ) ∧
          (2 : ℝ) ^ j ≤ (2 * B) / ((Y₀ : ℝ) ^ 2 * (2 : ℝ) ^ k) := by
        have hE_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast hE₀
        have hYZ_pos : (0 : ℝ) < (Y₀ : ℝ) ^ 2 * (2 : ℝ) ^ k := by positivity
        have hc1 : (E₀ : ℝ) * (2 : ℝ) ^ j ≤ 16 * (X₀ : ℝ) ^ 2 * (2 : ℝ) ^ k := by
          have : ((E₀ * A₀ : ℕ) : ℝ) ≤ ((16 * X₀ ^ 2 * Z₀ : ℕ) : ℝ) := by exact_mod_cast hEA_le
          dsimp [A₀, Z₀] at this; push_cast at this; linarith
        have hc2 : (2 : ℝ) ^ j * ((Y₀ : ℝ) ^ 2 * (2 : ℝ) ^ k) ≤ 2 * B := by
          have : ((A₀ * Y₀ ^ 2 * Z₀ : ℕ) : ℝ) ≤ ((2 * B_nat : ℕ) : ℝ) := by exact_mod_cast hA_bez
          dsimp [A₀, Z₀] at this; push_cast at this; linarith
        exact ⟨(le_div_iff₀ hE_pos).mpr (by linarith), (le_div_iff₀ hYZ_pos).mpr hc2⟩
      have hs5 := card_s5Triples_dyadic_le hB_large hX₀ hZ₀ hE₀ hA₀ hX_B hZ_B hZ_large
      -- Bound main part of hs5 * M_y by mainTerm k j
      have hmain_part :
          (s5DyadicConst *
            (1 + Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1)) *
            (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) * M_y ≤
          mainTerm k j := by
        dsimp [mainTerm]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        let u := (32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))
        have hu_ge1 : 1 ≤ u := by
          dsimp [u]
          rw [one_le_div (by positivity : (0 : ℝ) < (E₀ : ℝ) * (A₀ : ℝ))]
          have hc : ((E₀ * A₀ : ℕ) : ℝ) ≤ ((16 * X₀ ^ 2 * Z₀ : ℕ) : ℝ) := by exact_mod_cast hEA_le
          have hnn : (0 : ℝ) ≤ (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) := by positivity
          push_cast at hc; linarith
        have hmax_eq : max u 1 = u := max_eq_left hu_ge1
        have hlog_u : 1 + Real.log (max u 1) ≤
            12 * ((X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) /
              (Real.sqrt (E₀ : ℝ) * Real.sqrt (A₀ : ℝ)) := by
          rw [hmax_eq]
          refine (one_add_log_le_two_sqrt hu_ge1).trans ?_
          dsimp [u]
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg X₀),
            Real.sqrt_mul (Nat.cast_nonneg E₀)]
          have hs32 : 2 * Real.sqrt 32 ≤ 12 := by
            have hsq : (2 * Real.sqrt 32) ^ 2 ≤ (12 : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            have h := Real.sqrt_le_sqrt hsq
            rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at h
            exact h
          have hfac_nn : 0 ≤ ((X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) /
              (Real.sqrt (E₀ : ℝ) * Real.sqrt (A₀ : ℝ)) := by positivity
          calc 2 * (Real.sqrt 32 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ) /
                  (Real.sqrt (E₀ : ℝ) * Real.sqrt (A₀ : ℝ)))
              = (2 * Real.sqrt 32) * (((X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) /
                  (Real.sqrt (E₀ : ℝ) * Real.sqrt (A₀ : ℝ))) := by ring
            _ ≤ 12 * (((X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) /
                  (Real.sqrt (E₀ : ℝ) * Real.sqrt (A₀ : ℝ))) :=
                mul_le_mul_of_nonneg_right hs32 hfac_nn
            _ = _ := by ring
        have hsA_pos : 0 < Real.sqrt (A₀ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hA₀)
        have hcast_Z : (Z₀ : ℝ) = (2 : ℝ) ^ k := by dsimp [Z₀]; push_cast; rfl
        have hcast_A : (A₀ : ℝ) = (2 : ℝ) ^ j := by dsimp [A₀]; push_cast; rfl
        have hMy_eq : M_y = min ((48 / (E₀ : ℝ)) * (Y₀ : ℝ) ^ 2)
            ((12 * B) / ((X₀ : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2)) := by
          dsimp [M_y]; rw [hcast_Z]
        rw [← hMy_eq]
        refine mul_le_mul_of_nonneg_right ?_ hMy_nn
        calc s5DyadicConst * (1 + Real.log (max u 1)) * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)
            ≤ s5DyadicConst *
                (12 * ((X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) /
                  (Real.sqrt (E₀ : ℝ) * Real.sqrt (A₀ : ℝ))) *
                (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hlog_u s5DyadicConst_pos.le)
                    (Nat.cast_nonneg E₀))
                  (Nat.cast_nonneg A₀))
                (Nat.cast_nonneg Z₀)
          _ = (12 * s5DyadicConst * (X₀ : ℝ) / Real.sqrt (E₀ : ℝ)) *
                Real.sqrt (Z₀ : ℝ) * (E₀ : ℝ) * (Z₀ : ℝ) *
                ((Real.sqrt (A₀ : ℝ)) ^ 2 / Real.sqrt (A₀ : ℝ)) := by
              rw [Real.sq_sqrt (Nat.cast_nonneg A₀)]; ring
          _ = (12 * s5DyadicConst * (X₀ : ℝ) / Real.sqrt (E₀ : ℝ)) *
                Real.sqrt ((2 : ℝ) ^ k) * (E₀ : ℝ) * (2 : ℝ) ^ k *
                Real.sqrt ((2 : ℝ) ^ j) := by
              rw [sq, mul_div_cancel_right₀ _ hsA_pos.ne', hcast_Z, hcast_A]
      -- Bound boundary part of hs5 * M_y by 622080 * B / L^78
      have hbd_part :
          (51840 * L ^ 2 * ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ)) * M_y ≤
          622080 * B / L ^ 78 := by
        have hmin_XZ : ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 ≤ (X₀ : ℝ) * (Z₀ : ℝ) := by
          have : (min X₀ Z₀) ^ 2 ≤ X₀ * Z₀ := by
            rw [sq]; exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
          exact_mod_cast this
        have hmin_EA : ((min E₀ A₀ : ℕ) : ℝ) ≤ 4 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ) := by
          have h1 : (min E₀ A₀) ^ 2 ≤ 16 * X₀ ^ 2 * Z₀ := by
            rw [sq]; exact (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans hEA_le
          have hc : ((min E₀ A₀ : ℕ) : ℝ) ^ 2 ≤ (4 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) ^ 2 := by
            calc ((min E₀ A₀ : ℕ) : ℝ) ^ 2
                ≤ ((16 * X₀ ^ 2 * Z₀ : ℕ) : ℝ) := by exact_mod_cast h1
              _ = (4 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg Z₀)]
                  push_cast; ring
          have hsq := Real.sqrt_le_sqrt hc
          rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)] at hsq
          exact hsq
        have hMy2 : M_y ≤ (12 * B) / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := min_le_right _ _
        have hsZ_ge : 4 * L ^ 80 ≤ Real.sqrt (Z₀ : ℝ) := by
          have hsq : (4 * L ^ 80) ^ 2 ≤ (Z₀ : ℝ) := by
            calc (4 * L ^ 80) ^ 2 = 16 * L ^ 160 := by ring
              _ ≤ (Z₀ : ℝ) := hZ_large
          have h := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity)] at h
        have hX_ne : (X₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : X₀ ≠ 0)
        have hZ_pos : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast hZ₀
        have hsZ_pos : 0 < Real.sqrt (Z₀ : ℝ) := Real.sqrt_pos.mpr hZ_pos
        calc (51840 * L ^ 2 * ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ)) * M_y
            ≤ (51840 * L ^ 2 * ((X₀ : ℝ) * (Z₀ : ℝ)) *
                (4 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ))) *
              ((12 * B) / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) :=
              mul_le_mul
                (mul_le_mul
                  (mul_le_mul_of_nonneg_left hmin_XZ (by positivity))
                  hmin_EA (Nat.cast_nonneg _) (by positivity))
                hMy2 hMy_nn (by positivity)
          _ = ((2488320 * L ^ 2 * B) * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) * Real.sqrt (Z₀ : ℝ))) /
                (Real.sqrt (Z₀ : ℝ) * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) * Real.sqrt (Z₀ : ℝ))) := by
              have hz_sq : (Z₀ : ℝ) ^ 2 = (Z₀ : ℝ) * (Real.sqrt (Z₀ : ℝ)) ^ 2 := by
                rw [Real.sq_sqrt hZ_pos.le, sq]
              rw [hz_sq]; ring
          _ = (2488320 * L ^ 2 * B) / Real.sqrt (Z₀ : ℝ) :=
              mul_div_mul_right _ _ (by positivity)
          _ ≤ (2488320 * L ^ 2 * B) / (4 * L ^ 80) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsZ_ge
          _ = ((622080 * B) * (4 * L ^ 2)) / ((L ^ 78) * (4 * L ^ 2)) := by
              refine congrArg₂ (· / ·) (by ring) (by ring)
          _ = 622080 * B / L ^ 78 :=
              mul_div_mul_right _ _ (by positivity)
      calc ((Sh5 k j).card : ℝ)
          ≤ ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) * M_y := hcard_prod
        _ ≤ (s5DyadicConst *
              (1 + Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1)) *
              (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
            51840 * L ^ 2 * ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ)) * M_y :=
            mul_le_mul_of_nonneg_right hs5 hMy_nn
        _ ≤ mainTerm k j + 622080 * B / L ^ 78 := by
            rw [add_mul]; exact add_le_add hmain_part hbd_part
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have hmn : 0 ≤ mainTerm k j := by
        dsimp [mainTerm]
        by_cases hc : (2 : ℝ) ^ j ≤ (16 * (X₀ : ℝ) ^ 2 * (2 : ℝ) ^ k) / (E₀ : ℝ) ∧
            (2 : ℝ) ^ j ≤ (2 * B) / ((Y₀ : ℝ) ^ 2 * (2 : ℝ) ^ k)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          exact mul_nonneg (by positivity) (le_min (by positivity) (by positivity))
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      exact add_nonneg hmn (by positivity)
  -- Sum mainTerm k j over (k, j) ∈ range (K_Z + 1) ×ˢ range (K_A + 1) in 2 regimes of k!
  have hsum_main :
      (∑ kj ∈ KJ_all, mainTerm kj.1 kj.2) ≤ 142848 * s5DyadicConst * B := by
    rw [Finset.sum_product]
    let K_set := Finset.range (K_Z + 1)
    let K_lo := K_set.filter (fun k => (4 : ℝ) ^ k ≤ A_star)
    let K_hi := K_set.filter (fun k => Real.sqrt A_star ≤ (2 : ℝ) ^ k)
    have hcov_K : K_set ⊆ K_lo ∪ K_hi := by
      intro k hk
      rw [Finset.mem_union]
      by_cases hle : (4 : ℝ) ^ k ≤ A_star
      · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hle⟩)
      · refine Or.inr (Finset.mem_filter.mpr ⟨hk, ?_⟩)
        have hlt : A_star < ((2 : ℝ) ^ k) ^ 2 := by
          have : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
            rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
          rw [this]; exact lt_of_not_ge hle
        exact (Real.sqrt_le_sqrt hlt.le).trans (by rw [Real.sqrt_sq (by positivity)])
    have hmain_nn : ∀ k, 0 ≤ ∑ j ∈ Finset.range (K_A + 1), mainTerm k j := fun k =>
      Finset.sum_nonneg fun j _ => by
        dsimp [mainTerm]
        by_cases hc : (2 : ℝ) ^ j ≤ (16 * (X₀ : ℝ) ^ 2 * (2 : ℝ) ^ k) / (E₀ : ℝ) ∧
            (2 : ℝ) ^ j ≤ (2 * B) / ((Y₀ : ℝ) ^ 2 * (2 : ℝ) ^ k)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          exact mul_nonneg (by positivity) (le_min (by positivity) (by positivity))
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have hE_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast hE₀
    have hX_pos : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀
    have hY_pos : (0 : ℝ) < (Y₀ : ℝ) := by exact_mod_cast hY₀
    -- Regime 1: k ∈ K_lo ((4 : ℝ)^k ≤ A_star)
    have hlo_sum :
        (∑ k ∈ K_lo, ∑ j ∈ Finset.range (K_A + 1), mainTerm k j) ≤
          12288 * s5DyadicConst * B := by
      have hk_lo : ∀ k ∈ K_lo,
          (∑ j ∈ Finset.range (K_A + 1), mainTerm k j) ≤
            (9216 * s5DyadicConst * ((X₀ : ℝ) ^ 2 * (Y₀ : ℝ) ^ 2) / (E₀ : ℝ)) * (4 : ℝ) ^ k := by
        intro k _
        let M₁ : ℝ := (16 * (X₀ : ℝ) ^ 2 * (2 : ℝ) ^ k) / (E₀ : ℝ)
        have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
        let J₁ := (Finset.range (K_A + 1)).filter (fun j => (2 : ℝ) ^ j ≤ M₁)
        have hj_pt : ∀ j ∈ Finset.range (K_A + 1),
            mainTerm k j ≤
              (if (2 : ℝ) ^ j ≤ M₁ then
                ((576 * s5DyadicConst * (X₀ : ℝ) * (Y₀ : ℝ) ^ 2 / Real.sqrt (E₀ : ℝ)) *
                  ((2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k))) * Real.sqrt ((2 : ℝ) ^ j)
              else 0) := by
          intro j _
          dsimp [mainTerm]
          by_cases hc : (2 : ℝ) ^ j ≤ M₁ ∧
              (2 : ℝ) ^ j ≤ (2 * B) / ((Y₀ : ℝ) ^ 2 * (2 : ℝ) ^ k)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc.1)]
            have hmin1 :
                min ((48 / (E₀ : ℝ)) * (Y₀ : ℝ) ^ 2)
                  ((12 * B) / ((X₀ : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2)) ≤
                (48 / (E₀ : ℝ)) * (Y₀ : ℝ) ^ 2 := min_le_left _ _
            calc (12 * s5DyadicConst * (X₀ : ℝ) / Real.sqrt (E₀ : ℝ)) *
                  Real.sqrt ((2 : ℝ) ^ k) * (E₀ : ℝ) * (2 : ℝ) ^ k *
                  Real.sqrt ((2 : ℝ) ^ j) * _
                ≤ (12 * s5DyadicConst * (X₀ : ℝ) / Real.sqrt (E₀ : ℝ)) *
                    Real.sqrt ((2 : ℝ) ^ k) * (E₀ : ℝ) * (2 : ℝ) ^ k *
                    Real.sqrt ((2 : ℝ) ^ j) * ((48 / (E₀ : ℝ)) * (Y₀ : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hmin1 (by positivity)
              _ = ((576 * s5DyadicConst * (X₀ : ℝ) * (Y₀ : ℝ) ^ 2 / Real.sqrt (E₀ : ℝ)) *
                    ((2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k))) * Real.sqrt ((2 : ℝ) ^ j) *
                    ((E₀ : ℝ) / (E₀ : ℝ)) := by ring
              _ = _ := by rw [div_self hE_pos.ne', mul_one]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
            by_cases hc1 : (2 : ℝ) ^ j ≤ M₁
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hc1)]; positivity
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hc1)]
        have hsM₁ : Real.sqrt M₁ =
            (4 * (X₀ : ℝ) * Real.sqrt ((2 : ℝ) ^ k)) / Real.sqrt (E₀ : ℝ) := by
          have hs16 : Real.sqrt 16 = 4 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          dsimp [M₁]
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by norm_num), Real.sqrt_sq hX_pos.le, hs16]
        calc (∑ j ∈ Finset.range (K_A + 1), mainTerm k j)
            ≤ ∑ j ∈ Finset.range (K_A + 1),
                (if (2 : ℝ) ^ j ≤ M₁ then
                  ((576 * s5DyadicConst * (X₀ : ℝ) * (Y₀ : ℝ) ^ 2 / Real.sqrt (E₀ : ℝ)) *
                    ((2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k))) * Real.sqrt ((2 : ℝ) ^ j)
                else 0) := Finset.sum_le_sum hj_pt
          _ = ((576 * s5DyadicConst * (X₀ : ℝ) * (Y₀ : ℝ) ^ 2 / Real.sqrt (E₀ : ℝ)) *
                ((2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k))) *
              (∑ j ∈ J₁, Real.sqrt ((2 : ℝ) ^ j)) := by
              rw [← sum_filter_real, ← Finset.mul_sum]
          _ ≤ ((576 * s5DyadicConst * (X₀ : ℝ) * (Y₀ : ℝ) ^ 2 / Real.sqrt (E₀ : ℝ)) *
                ((2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k))) * (4 * Real.sqrt M₁) :=
              mul_le_mul_of_nonneg_left (sum_sqrt_pow_two_le_of_le hM₁_nn) (by positivity)
          _ = (9216 * s5DyadicConst * ((X₀ : ℝ) ^ 2 * (Y₀ : ℝ) ^ 2) / (Real.sqrt (E₀ : ℝ)) ^ 2) *
                ((2 : ℝ) ^ k * (Real.sqrt ((2 : ℝ) ^ k)) ^ 2) := by
              rw [hsM₁]; ring
          _ = (9216 * s5DyadicConst * ((X₀ : ℝ) ^ 2 * (Y₀ : ℝ) ^ 2) / (E₀ : ℝ)) * (4 : ℝ) ^ k := by
              rw [Real.sq_sqrt hE_pos.le, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
              have : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
                rw [← mul_pow]; norm_num
              rw [this]
      calc (∑ k ∈ K_lo, ∑ j ∈ Finset.range (K_A + 1), mainTerm k j)
          ≤ ∑ k ∈ K_lo,
              (9216 * s5DyadicConst * ((X₀ : ℝ) ^ 2 * (Y₀ : ℝ) ^ 2) / (E₀ : ℝ)) * (4 : ℝ) ^ k :=
            Finset.sum_le_sum hk_lo
        _ = (9216 * s5DyadicConst * ((X₀ : ℝ) ^ 2 * (Y₀ : ℝ) ^ 2) / (E₀ : ℝ)) *
              (∑ k ∈ K_lo, (4 : ℝ) ^ k) := by rw [← Finset.mul_sum]
        _ ≤ (9216 * s5DyadicConst * ((X₀ : ℝ) ^ 2 * (Y₀ : ℝ) ^ 2) / (E₀ : ℝ)) *
              ((4 / 3 : ℝ) * A_star) :=
            mul_le_mul_of_nonneg_left (sum_pow_four_le_of_le hAstar_nn) (by positivity)
        _ = (12288 * s5DyadicConst * B) *
              (((X₀ : ℝ) ^ 2 * (Y₀ : ℝ) ^ 2 * (E₀ : ℝ)) /
                ((X₀ : ℝ) ^ 2 * (Y₀ : ℝ) ^ 2 * (E₀ : ℝ))) := by
            dsimp [A_star]; ring
        _ = 12288 * s5DyadicConst * B := by
            rw [div_self (by positivity), mul_one]
    -- Regime 2: k ∈ K_hi (√A_star ≤ (2 : ℝ)^k)
    have hhi_sum :
        (∑ k ∈ K_hi, ∑ j ∈ Finset.range (K_A + 1), mainTerm k j) ≤
          6912 * s5DyadicConst * B := by
      have hk_hi : ∀ k ∈ K_hi,
          (∑ j ∈ Finset.range (K_A + 1), mainTerm k j) ≤
            (3456 * s5DyadicConst * B) * (Real.sqrt A_star * ((1 : ℝ) / (2 : ℝ) ^ k)) := by
        intro k _
        let M₂ : ℝ := (2 * B) / ((Y₀ : ℝ) ^ 2 * (2 : ℝ) ^ k)
        have hM₂_nn : 0 ≤ M₂ := by dsimp [M₂]; positivity
        let J₂ := (Finset.range (K_A + 1)).filter (fun j => (2 : ℝ) ^ j ≤ M₂)
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hj_pt : ∀ j ∈ Finset.range (K_A + 1),
            mainTerm k j ≤
              (if (2 : ℝ) ^ j ≤ M₂ then
                ((144 * s5DyadicConst * B * Real.sqrt (E₀ : ℝ)) /
                  ((X₀ : ℝ) * Real.sqrt ((2 : ℝ) ^ k))) * Real.sqrt ((2 : ℝ) ^ j)
              else 0) := by
          intro j _
          dsimp [mainTerm]
          by_cases hc : (2 : ℝ) ^ j ≤ (16 * (X₀ : ℝ) ^ 2 * (2 : ℝ) ^ k) / (E₀ : ℝ) ∧
              (2 : ℝ) ^ j ≤ M₂
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc.2)]
            have hmin2 :
                min ((48 / (E₀ : ℝ)) * (Y₀ : ℝ) ^ 2)
                  ((12 * B) / ((X₀ : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2)) ≤
                (12 * B) / ((X₀ : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2) := min_le_right _ _
            have hsE_pos : 0 < Real.sqrt (E₀ : ℝ) := Real.sqrt_pos.mpr hE_pos
            have hs2k_pos : 0 < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr h2k_pos
            calc (12 * s5DyadicConst * (X₀ : ℝ) / Real.sqrt (E₀ : ℝ)) *
                  Real.sqrt ((2 : ℝ) ^ k) * (E₀ : ℝ) * (2 : ℝ) ^ k *
                  Real.sqrt ((2 : ℝ) ^ j) * _
                ≤ (12 * s5DyadicConst * (X₀ : ℝ) / Real.sqrt (E₀ : ℝ)) *
                    Real.sqrt ((2 : ℝ) ^ k) * (E₀ : ℝ) * (2 : ℝ) ^ k *
                    Real.sqrt ((2 : ℝ) ^ j) *
                    ((12 * B) / ((X₀ : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hmin2 (by positivity)
              _ = (((144 * s5DyadicConst * B * Real.sqrt (E₀ : ℝ)) /
                      ((X₀ : ℝ) * Real.sqrt ((2 : ℝ) ^ k))) * Real.sqrt ((2 : ℝ) ^ j)) *
                    (((X₀ : ℝ) * Real.sqrt (E₀ : ℝ) * ((2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ) ^ k)) /
                      ((X₀ : ℝ) * Real.sqrt (E₀ : ℝ) * ((2 : ℝ) ^ k) *
                        Real.sqrt ((2 : ℝ) ^ k))) := by
                  set sE : ℝ := Real.sqrt (E₀ : ℝ)
                  set s2k : ℝ := Real.sqrt ((2 : ℝ) ^ k)
                  have hE_sq : (E₀ : ℝ) = sE ^ 2 := (Real.sq_sqrt hE_pos.le).symm
                  have hk_sq : ((2 : ℝ) ^ k) ^ 2 = ((2 : ℝ) ^ k) * s2k ^ 2 := by
                    dsimp [s2k]; rw [Real.sq_sqrt h2k_pos.le, sq]
                  rw [hE_sq, hk_sq]
                  ring
              _ = _ := by
                  rw [div_self (by positivity), mul_one]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
            by_cases hc2 : (2 : ℝ) ^ j ≤ M₂
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)]; positivity
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)]
        have hsM₂ : Real.sqrt M₂ ≤
            (2 * Real.sqrt B) / ((Y₀ : ℝ) * Real.sqrt ((2 : ℝ) ^ k)) := by
          dsimp [M₂]
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
            Real.sqrt_mul (by positivity), Real.sqrt_sq hY_pos.le]
          have hs2 : Real.sqrt 2 ≤ 2 := by
            have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
            rwa [Real.sqrt_sq (by norm_num)] at h
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg B)) (by positivity)
        have hsA : Real.sqrt A_star =
            (Real.sqrt (E₀ : ℝ) * Real.sqrt B) / ((X₀ : ℝ) * (Y₀ : ℝ)) := by
          dsimp [A_star]
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg E₀),
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hX_pos.le, Real.sqrt_sq hY_pos.le]
        calc (∑ j ∈ Finset.range (K_A + 1), mainTerm k j)
            ≤ ∑ j ∈ Finset.range (K_A + 1),
                (if (2 : ℝ) ^ j ≤ M₂ then
                  ((144 * s5DyadicConst * B * Real.sqrt (E₀ : ℝ)) /
                    ((X₀ : ℝ) * Real.sqrt ((2 : ℝ) ^ k))) * Real.sqrt ((2 : ℝ) ^ j)
                else 0) := Finset.sum_le_sum hj_pt
          _ = ((144 * s5DyadicConst * B * Real.sqrt (E₀ : ℝ)) /
                ((X₀ : ℝ) * Real.sqrt ((2 : ℝ) ^ k))) *
              (∑ j ∈ J₂, Real.sqrt ((2 : ℝ) ^ j)) := by
              rw [← sum_filter_real, ← Finset.mul_sum]
          _ ≤ ((144 * s5DyadicConst * B * Real.sqrt (E₀ : ℝ)) /
                ((X₀ : ℝ) * Real.sqrt ((2 : ℝ) ^ k))) *
              (4 * ((2 * Real.sqrt B) / ((Y₀ : ℝ) * Real.sqrt ((2 : ℝ) ^ k)))) :=
              mul_le_mul_of_nonneg_left
                ((sum_sqrt_pow_two_le_of_le hM₂_nn).trans
                  (mul_le_mul_of_nonneg_left hsM₂ (by norm_num)))
                (by positivity)
          _ = (1152 * s5DyadicConst * B) *
                (((Real.sqrt (E₀ : ℝ) * Real.sqrt B) / ((X₀ : ℝ) * (Y₀ : ℝ))) *
                  ((1 : ℝ) / (Real.sqrt ((2 : ℝ) ^ k)) ^ 2)) := by ring
          _ = (1152 * s5DyadicConst * B) *
                (Real.sqrt A_star * ((1 : ℝ) / (2 : ℝ) ^ k)) := by
              rw [hsA, Real.sq_sqrt h2k_pos.le]
          _ ≤ (3456 * s5DyadicConst * B) *
                (Real.sqrt A_star * ((1 : ℝ) / (2 : ℝ) ^ k)) := by
              have hnn : 0 ≤ s5DyadicConst * B * (Real.sqrt A_star * ((1 : ℝ) / (2 : ℝ) ^ k)) :=
                mul_nonneg (mul_nonneg s5DyadicConst_pos.le hB_pos.le) (by positivity)
              linarith
      calc (∑ k ∈ K_hi, ∑ j ∈ Finset.range (K_A + 1), mainTerm k j)
          ≤ ∑ k ∈ K_hi,
              (3456 * s5DyadicConst * B) * (Real.sqrt A_star * ((1 : ℝ) / (2 : ℝ) ^ k)) :=
            Finset.sum_le_sum hk_hi
        _ = (3456 * s5DyadicConst * B) *
              (Real.sqrt A_star * (∑ k ∈ K_hi, (1 : ℝ) / (2 : ℝ) ^ k)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (3456 * s5DyadicConst * B) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_pow_two_ge_le (Real.sqrt_nonneg A_star))
              (mul_nonneg (mul_nonneg (by norm_num) s5DyadicConst_pos.le) hB_pos.le)
        _ = 6912 * s5DyadicConst * B := by ring
    calc (∑ k ∈ K_set, ∑ j ∈ Finset.range (K_A + 1), mainTerm k j)
        ≤ ∑ k ∈ K_lo ∪ K_hi, ∑ j ∈ Finset.range (K_A + 1), mainTerm k j :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov_K (fun k _ _ => hmain_nn k)
      _ ≤ (∑ k ∈ K_lo, ∑ j ∈ Finset.range (K_A + 1), mainTerm k j) +
            (∑ k ∈ K_hi, ∑ j ∈ Finset.range (K_A + 1), mainTerm k j) :=
          sum_union_nonneg_le K_lo K_hi _ hmain_nn
      _ ≤ 12288 * s5DyadicConst * B + 6912 * s5DyadicConst * B :=
          add_le_add hlo_sum hhi_sum
      _ ≤ 142848 * s5DyadicConst * B := by
          have := mul_nonneg s5DyadicConst_pos.le hB_pos.le; linarith
  -- Boundary sum across KJ_all
  have hsum_bd :
      (KJ_all.card : ℝ) * (622080 * B / L ^ 78) ≤ 15552000 * B := by
    have hcard_KJ : (KJ_all.card : ℝ) ≤ 25 * L ^ 2 := by
      dsimp [KJ_all]
      rw [Finset.card_product, Nat.cast_mul, Finset.card_range, Finset.card_range]
      calc ((K_Z + 1 : ℕ) : ℝ) * ((K_A + 1 : ℕ) : ℝ)
          ≤ (5 * L) * (5 * L) :=
            mul_le_mul hKZ_le hKA_le (Nat.cast_nonneg _) (by positivity)
        _ = 25 * L ^ 2 := by ring
    have hL2_L78 : L ^ 2 ≤ L ^ 78 := pow_le_pow_right₀ hL1 (by omega)
    calc (KJ_all.card : ℝ) * (622080 * B / L ^ 78)
        ≤ (25 * L ^ 2) * (622080 * B / L ^ 78) :=
          mul_le_mul_of_nonneg_right hcard_KJ (by positivity)
      _ = (15552000 * B) * (L ^ 2 / L ^ 78) := by ring
      _ ≤ (15552000 * B) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hL_pos 78)).mpr hL2_L78) (by positivity)
      _ = 15552000 * B := mul_one _
  have hnat_cov : (foldedShellXYE B X₀ Y₀ E₀).card ≤ ∑ kj ∈ KJ_all, (Sh5 kj.1 kj.2).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc ((foldedShellXYE B X₀ Y₀ E₀).card : ℝ)
      ≤ ∑ kj ∈ KJ_all, ((Sh5 kj.1 kj.2).card : ℝ) := by exact_mod_cast hnat_cov
    _ ≤ ∑ kj ∈ KJ_all, (mainTerm kj.1 kj.2 + 622080 * B / L ^ 78) :=
        Finset.sum_le_sum hkj_bound
    _ = (∑ kj ∈ KJ_all, mainTerm kj.1 kj.2) +
          (KJ_all.card : ℝ) * (622080 * B / L ^ 78) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 142848 * s5DyadicConst * B + 15552000 * B := add_le_add hsum_main hsum_bd
    _ = foldedShellXYEConst * B := by unfold foldedShellXYEConst; ring


/-! ### Three Folded Large-`Z` Shavings (`SmallX`, `NearDiag`, `SmallF1`) -/

private lemma nat_log2_succ_le_five_log {B : ℝ} (hB_large : Real.exp 32 ≤ B)
    {M : ℕ} (hM_pos : 1 ≤ M) (hM_le : (M : ℝ) ≤ 2 * B) :
    ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 5 * Real.log B := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hp := Real.exp_pos (1 / 2 : ℝ)
    have hm := mul_le_mul_of_nonneg_left h1 hp.le
    rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
  let K := Nat.log 2 M
  have hexp_K : Real.exp ((K : ℝ) * (1 / 2 : ℝ)) ≤ Real.exp (2 * Real.log B) := by
    rw [Real.exp_nat_mul]
    have hk2 : (2 : ℝ) ^ K ≤ (M : ℝ) := by
      have hnat := Nat.pow_log_le_self 2 (by omega : M ≠ 0)
      have hc : ((2 ^ K : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnat
      push_cast at hc; exact hc
    have h2B : 2 * B ≤ B * B := mul_le_mul_of_nonneg_right (by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith) hB_pos.le
    calc (Real.exp (1 / 2 : ℝ)) ^ K
        ≤ (2 : ℝ) ^ K := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_half K
      _ ≤ 2 * B := hk2.trans hM_le
      _ ≤ B * B := h2B
      _ = Real.exp (2 * Real.log B) := by rw [two_mul, Real.exp_add, Real.exp_log hB_pos]
  have := Real.exp_le_exp.mp hexp_K
  push_cast; linarith

private lemma openTriple_mem_dyadic_XYE {B : ℝ} (_hB_pos : 0 < B)
    {t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)} (ht_op : t ∈ openTriplesFinset B) :
    let B_nat := Nat.floor B
    let mx := Nat.log 2 (MaxNorm2 t.1)
    let my := Nat.log 2 (MaxNorm2 t.2.1)
    let me := Nat.log 2 (Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2))
    mx ∈ Finset.range (Nat.log 2 B_nat + 1) ∧
    my ∈ Finset.range (Nat.log 2 B_nat + 1) ∧
    me ∈ Finset.range (Nat.log 2 (2 * B_nat) + 1) ∧
    2 ^ mx ≤ MaxNorm2 t.1 ∧ MaxNorm2 t.1 < 2 * 2 ^ mx ∧
    2 ^ my ≤ MaxNorm2 t.2.1 ∧ MaxNorm2 t.2.1 < 2 * 2 ^ my ∧
    2 ^ me ≤ Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) ∧
    Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) < 2 * 2 ^ me := by
  intro B_nat mx my me
  obtain ⟨⟨hx, hy, hz, hF1, _⟩, hH_r⟩ := mem_openTriplesFinset_iff.mp ht_op
  have hH : chartHeightNat t.1 t.2.1 t.2.2 ≤ B_nat := Nat.le_floor hH_r
  have hp := prod_maxNorm2_le_chartHeightNat (x := t.1) (y := t.2.1) (z := t.2.2) hF1
  have hx_pos := hx.maxNorm2_pos
  have hy_pos := hy.maxNorm2_pos
  have hz_pos := hz.maxNorm2_pos
  have hx_le : MaxNorm2 t.1 ≤ B_nat := by
    have h1 : MaxNorm2 t.1 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by
      calc MaxNorm2 t.1 = (MaxNorm2 t.1 * 1) * 1 := by ring
        _ ≤ (MaxNorm2 t.1 * MaxNorm2 t.2.1) * (MaxNorm2 t.2.2) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl hy_pos) (Nat.one_le_pow 2 _ hz_pos)
    exact h1.trans (hp.trans hH)
  have hy_le : MaxNorm2 t.2.1 ≤ B_nat := by
    have h1 : MaxNorm2 t.2.1 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by
      calc MaxNorm2 t.2.1 = (1 * MaxNorm2 t.2.1) * 1 := by ring
        _ ≤ (MaxNorm2 t.1 * MaxNorm2 t.2.1) * (MaxNorm2 t.2.2) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul hx_pos le_rfl) (Nat.one_le_pow 2 _ hz_pos)
    exact h1.trans (hp.trans hH)
  obtain ⟨he_pos, he_F1, hF1_2H⟩ := gcd_and_F1Int_le_two_chartHeightNat hz hF1
  have he_le : Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) ≤ 2 * B_nat :=
    he_F1.trans (hF1_2H.trans (Nat.mul_le_mul_left 2 hH))
  have hx_hi : MaxNorm2 t.1 < 2 * 2 ^ mx := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (MaxNorm2 t.1)
    rwa [pow_succ, mul_comm] at this
  have hy_hi : MaxNorm2 t.2.1 < 2 * 2 ^ my := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (MaxNorm2 t.2.1)
    rwa [pow_succ, mul_comm] at this
  have he_hi : Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) < 2 * 2 ^ me := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2)
      (Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2))
    rwa [pow_succ, mul_comm] at this
  exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hx_le)),
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hy_le)),
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) he_le)),
    Nat.pow_log_le_self 2 (by omega), hx_hi,
    Nat.pow_log_le_self 2 (by omega), hy_hi,
    Nat.pow_log_le_self 2 (by omega), he_hi⟩

/-- **Shaving 2 (`SmallX`)**: folded large-`Z` triples with `MaxNorm2 x ≤ X_cut B` contribute
    `O(B (log B)² (log log B)) ≤ C B (log B)² (log log B)²`. -/
theorem card_small_x_cut_folded_le :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, Real.exp 32 ≤ B →
      (((openTriplesFinset B).filter fun t =>
          MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
          Z_cut B < MaxNorm2 t.2.2 ∧
          MaxNorm2 t.1 ≤ X_cut B).card : ℝ) ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  refine ⟨5100 * foldedShellXYEConst, by have := foldedShellXYEConst_pos; positivity, ?_⟩
  intro B hB_large
  let L := Real.log B
  let LL := Real.log L
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have hL_pos : 0 < L := by linarith
  have hLL_ge1 : 1 ≤ LL := by
    dsimp [LL]
    have hexp1 : Real.exp 1 ≤ L := by
      have : Real.exp 1 ≤ 4 := by
        have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h
        have hp := Real.exp_pos (1 / 2 : ℝ)
        have hm := mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹) hp.le
        rw [mul_inv_cancel₀ hp.ne'] at hm
        have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num
        rw [hsq]; nlinarith
      linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp1
  let B_nat := Nat.floor B
  have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hBnat_pos : 1 ≤ B_nat := Nat.floor_pos.mpr (by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith)
  let K_B := Nat.log 2 B_nat
  let K_E := Nat.log 2 (2 * B_nat)
  let MX := (Finset.range (K_B + 1)).filter
    (fun m => (1 : ℝ) ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ (1 : ℝ) * L ^ 101)
  let MY := Finset.range (K_B + 1)
  let ME := Finset.range (K_E + 1)
  let Idx := MX ×ˢ (MY ×ˢ ME)
  let S_target := (openTriplesFinset B).filter fun t =>
    MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧ Z_cut B < MaxNorm2 t.2.2 ∧ MaxNorm2 t.1 ≤ X_cut B
  have hcov : S_target ⊆ Idx.biUnion (fun p => foldedShellXYE B (2 ^ p.1) (2 ^ p.2.1) (2 ^ p.2.2)) := by
    intro t ht
    obtain ⟨ht_op, hxy, hz_cut, hx_cut⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmx_r, hmy_r, hme_r, hx_lo, hx_hi, hy_lo, hy_hi, he_lo, he_hi⟩ :=
      openTriple_mem_dyadic_XYE hB_pos ht_op
    let mx := Nat.log 2 (MaxNorm2 t.1)
    let my := Nat.log 2 (MaxNorm2 t.2.1)
    let me := Nat.log 2 (Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2))
    have hmx_MX : mx ∈ MX := by
      refine Finset.mem_filter.mpr ⟨hmx_r, one_le_pow₀ (by norm_num), ?_⟩
      have h1 : ((2 ^ mx : ℕ) : ℝ) ≤ (X_cut B : ℝ) := by exact_mod_cast (hx_lo.trans hx_cut)
      have h2 : (X_cut B : ℝ) ≤ 32 * L ^ 100 := Nat.floor_le (by positivity)
      have h3 : 32 * L ^ 100 ≤ 1 * L ^ 101 := by
        have : 32 * L ^ 100 ≤ L * L ^ 100 :=
          mul_le_mul_of_nonneg_right hL_ge32 (pow_nonneg hL_pos.le 100)
        linarith [show L * L ^ 100 = 1 * L ^ 101 by ring]
      push_cast at h1; exact h1.trans (h2.trans h3)
    exact Finset.mem_biUnion.mpr ⟨(mx, (my, me)),
      Finset.mem_product.mpr ⟨hmx_MX, Finset.mem_product.mpr ⟨hmy_r, hme_r⟩⟩,
      Finset.mem_filter.mpr ⟨ht_op, hxy, hz_cut, hx_lo, hx_hi, hy_lo, hy_hi, he_lo, he_hi⟩⟩
  have hMX_card : (MX.card : ℝ) ≤ 204 * LL ^ 2 := by
    have h1 := card_dyadic_ratio_filter_le K_B zero_lt_one
      (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L) (n := 101))
    change (MX.card : ℝ) ≤ 2 * Real.log (L ^ 101) + 1 at h1
    rw [Real.log_pow] at h1
    change (MX.card : ℝ) ≤ 2 * (101 * LL) + 1 at h1
    nlinarith
  have hMY_card : (MY.card : ℝ) ≤ 5 * L := by
    dsimp [MY]; rw [Finset.card_range]
    exact nat_log2_succ_le_five_log hB_large hBnat_pos (by linarith)
  have hME_card : (ME.card : ℝ) ≤ 5 * L := by
    dsimp [ME]; rw [Finset.card_range]
    exact nat_log2_succ_le_five_log hB_large (by omega) (by push_cast; linarith)
  have hpt : ∀ p ∈ Idx,
      ((foldedShellXYE B (2 ^ p.1) (2 ^ p.2.1) (2 ^ p.2.2)).card : ℝ) ≤
        foldedShellXYEConst * B := by
    intro p hp
    have hmx_r : p.1 < K_B + 1 :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
    have hX_B : ((2 ^ p.1 : ℕ) : ℝ) ≤ 2 * B := by
      have hnat : 2 ^ p.1 ≤ B_nat :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ hmx_r)).trans
          (Nat.pow_log_le_self 2 (by omega))
      linarith [show ((2 ^ p.1 : ℕ) : ℝ) ≤ (B_nat : ℝ) by exact_mod_cast hnat]
    exact card_folded_shell_XYE_le hB_large
      (Nat.one_le_pow _ 2 (by norm_num))
      (Nat.one_le_pow _ 2 (by norm_num))
      (Nat.one_le_pow _ 2 (by norm_num)) hX_B
  have hnat : S_target.card ≤ ∑ p ∈ Idx, (foldedShellXYE B (2 ^ p.1) (2 ^ p.2.1) (2 ^ p.2.2)).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hIdx_card : (Idx.card : ℝ) ≤ 5100 * L ^ 2 * LL ^ 2 := by
    dsimp [Idx]
    rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
    calc (MX.card : ℝ) * ((MY.card : ℝ) * (ME.card : ℝ))
        ≤ (204 * LL ^ 2) * ((5 * L) * (5 * L)) :=
          mul_le_mul hMX_card
            (mul_le_mul hMY_card hME_card (Nat.cast_nonneg _) (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
      _ = 5100 * L ^ 2 * LL ^ 2 := by ring
  calc (S_target.card : ℝ)
      ≤ ∑ p ∈ Idx, ((foldedShellXYE B (2 ^ p.1) (2 ^ p.2.1) (2 ^ p.2.2)).card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ ∑ _p ∈ Idx, foldedShellXYEConst * B := Finset.sum_le_sum hpt
    _ = (Idx.card : ℝ) * (foldedShellXYEConst * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5100 * L ^ 2 * LL ^ 2) * (foldedShellXYEConst * B) :=
        mul_le_mul_of_nonneg_right hIdx_card
          (mul_nonneg foldedShellXYEConst_pos.le hB_pos.le)
    _ = (5100 * foldedShellXYEConst) * B * L ^ 2 * LL ^ 2 := by ring

/-- **Shaving 3 (`NearDiag`)**: folded large-`Z` triples with
    `MaxNorm2 y ≤ K_diag B * MaxNorm2 x` contribute
    `O(B (log B)² (log log B)) ≤ C B (log B)² (log log B)²`. -/
theorem card_near_diag_folded_le :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, Real.exp 32 ≤ B →
      (((openTriplesFinset B).filter fun t =>
          MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
          Z_cut B < MaxNorm2 t.2.2 ∧
          MaxNorm2 t.2.1 ≤ K_diag B * MaxNorm2 t.1).card : ℝ) ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  refine ⟨3100 * foldedShellXYEConst, by have := foldedShellXYEConst_pos; positivity, ?_⟩
  intro B hB_large
  let L := Real.log B
  let LL := Real.log L
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have hL_pos : 0 < L := by linarith
  have hLL_ge1 : 1 ≤ LL := by
    dsimp [LL]
    have hexp1 : Real.exp 1 ≤ L := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹) hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm
      have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      have : Real.exp 1 ≤ 4 := by rw [hsq]; nlinarith
      linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp1
  let B_nat := Nat.floor B
  have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hBnat_pos : 1 ≤ B_nat := Nat.floor_pos.mpr (by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith)
  let K_B := Nat.log 2 B_nat
  let K_E := Nat.log 2 (2 * B_nat)
  let MX := Finset.range (K_B + 1)
  let MY (mx : ℕ) := (Finset.range (K_B + 1)).filter
    (fun my => (((2 : ℝ) ^ mx) / 2) ≤ (2 : ℝ) ^ my ∧
      (2 : ℝ) ^ my ≤ (((2 : ℝ) ^ mx) / 2) * L ^ 61)
  let ME := Finset.range (K_E + 1)
  let Idx := (MX.sigma MY) ×ˢ ME
  let S_target := (openTriplesFinset B).filter fun t =>
    MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧ Z_cut B < MaxNorm2 t.2.2 ∧
    MaxNorm2 t.2.1 ≤ K_diag B * MaxNorm2 t.1
  have hcov : S_target ⊆
      Idx.biUnion (fun p => foldedShellXYE B (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2)) := by
    intro t ht
    obtain ⟨ht_op, hxy, hz_cut, hdiag⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmx_r, hmy_r, hme_r, hx_lo, hx_hi, hy_lo, hy_hi, he_lo, he_hi⟩ :=
      openTriple_mem_dyadic_XYE hB_pos ht_op
    let mx := Nat.log 2 (MaxNorm2 t.1)
    let my := Nat.log 2 (MaxNorm2 t.2.1)
    let me := Nat.log 2 (Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2))
    have hmy_MY : my ∈ MY mx := by
      refine Finset.mem_filter.mpr ⟨hmy_r, ?_, ?_⟩
      · have hnat : 2 ^ mx ≤ 2 * 2 ^ my := (hx_lo.trans hxy).trans hy_hi.le
        have hc : ((2 ^ mx : ℕ) : ℝ) ≤ ((2 * 2 ^ my : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hc; linarith
      · have hnat : 2 ^ my ≤ K_diag B * (2 * 2 ^ mx) :=
          (hy_lo.trans hdiag).trans (Nat.mul_le_mul_left _ hx_hi.le)
        have hc : (2 : ℝ) ^ my ≤ (K_diag B : ℝ) * (2 * (2 : ℝ) ^ mx) := by
          have : ((2 ^ my : ℕ) : ℝ) ≤ ((K_diag B * (2 * 2 ^ mx) : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at this; exact this
        have hk_le : (K_diag B : ℝ) ≤ L ^ 60 := Nat.floor_le (by positivity)
        have h4L60 : 4 * L ^ 60 ≤ L ^ 61 := by
          have : 4 * L ^ 60 ≤ L * L ^ 60 :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL_pos.le 60)
          linarith [show L * L ^ 60 = L ^ 61 by ring]
        calc (2 : ℝ) ^ my
            ≤ (K_diag B : ℝ) * (2 * (2 : ℝ) ^ mx) := hc
          _ ≤ L ^ 60 * (2 * (2 : ℝ) ^ mx) :=
              mul_le_mul_of_nonneg_right hk_le (by positivity)
          _ = (((2 : ℝ) ^ mx) / 2) * (4 * L ^ 60) := by ring
          _ ≤ (((2 : ℝ) ^ mx) / 2) * L ^ 61 :=
              mul_le_mul_of_nonneg_left h4L60 (by positivity)
    exact Finset.mem_biUnion.mpr ⟨(⟨mx, my⟩, me),
      Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨hmx_r, hmy_MY⟩, hme_r⟩,
      Finset.mem_filter.mpr ⟨ht_op, hxy, hz_cut, hx_lo, hx_hi, hy_lo, hy_hi, he_lo, he_hi⟩⟩
  have hMY_card : ∀ mx : ℕ, ((MY mx).card : ℝ) ≤ 124 * LL ^ 2 := by
    intro mx
    have h1 := card_dyadic_ratio_filter_le K_B (by positivity : 0 < ((2 : ℝ) ^ mx) / 2)
      (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L) (n := 61))
    change ((MY mx).card : ℝ) ≤ 2 * Real.log (L ^ 61) + 1 at h1
    rw [Real.log_pow] at h1
    change ((MY mx).card : ℝ) ≤ 2 * (61 * LL) + 1 at h1
    nlinarith
  have hMX_card : (MX.card : ℝ) ≤ 5 * L := by
    dsimp [MX]; rw [Finset.card_range]
    exact nat_log2_succ_le_five_log hB_large hBnat_pos (by linarith)
  have hME_card : (ME.card : ℝ) ≤ 5 * L := by
    dsimp [ME]; rw [Finset.card_range]
    exact nat_log2_succ_le_five_log hB_large (by omega) (by push_cast; linarith)
  have hIdx_card : (Idx.card : ℝ) ≤ 3100 * L ^ 2 * LL ^ 2 := by
    have hsig : ((MX.sigma MY).card : ℝ) ≤ 620 * L * LL ^ 2 := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc (∑ mx ∈ MX, ((MY mx).card : ℝ))
          ≤ ∑ _mx ∈ MX, 124 * LL ^ 2 := Finset.sum_le_sum fun mx _ => hMY_card mx
        _ = (MX.card : ℝ) * (124 * LL ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 * L) * (124 * LL ^ 2) :=
            mul_le_mul_of_nonneg_right hMX_card (by positivity)
        _ = 620 * L * LL ^ 2 := by ring
    dsimp [Idx]; rw [Finset.card_product, Nat.cast_mul]
    calc ((MX.sigma MY).card : ℝ) * (ME.card : ℝ)
        ≤ (620 * L * LL ^ 2) * (5 * L) :=
          mul_le_mul hsig hME_card (Nat.cast_nonneg _) (by positivity)
      _ = 3100 * L ^ 2 * LL ^ 2 := by ring
  have hpt : ∀ p ∈ Idx,
      ((foldedShellXYE B (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2)).card : ℝ) ≤
        foldedShellXYEConst * B := by
    intro p hp
    have hmx_r : p.1.1 < K_B + 1 :=
      Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_product.mp hp).1).1
    have hX_B : ((2 ^ p.1.1 : ℕ) : ℝ) ≤ 2 * B := by
      have hnat : 2 ^ p.1.1 ≤ B_nat :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ hmx_r)).trans
          (Nat.pow_log_le_self 2 (by omega))
      linarith [show ((2 ^ p.1.1 : ℕ) : ℝ) ≤ (B_nat : ℝ) by exact_mod_cast hnat]
    exact card_folded_shell_XYE_le hB_large
      (Nat.one_le_pow _ 2 (by norm_num))
      (Nat.one_le_pow _ 2 (by norm_num))
      (Nat.one_le_pow _ 2 (by norm_num)) hX_B
  have hnat : S_target.card ≤
      ∑ p ∈ Idx, (foldedShellXYE B (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2)).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc (S_target.card : ℝ)
      ≤ ∑ p ∈ Idx, ((foldedShellXYE B (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2)).card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ ∑ _p ∈ Idx, foldedShellXYEConst * B := Finset.sum_le_sum hpt
    _ = (Idx.card : ℝ) * (foldedShellXYEConst * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3100 * L ^ 2 * LL ^ 2) * (foldedShellXYEConst * B) :=
        mul_le_mul_of_nonneg_right hIdx_card
          (mul_nonneg foldedShellXYEConst_pos.le hB_pos.le)
    _ = (3100 * foldedShellXYEConst) * B * L ^ 2 * LL ^ 2 := by ring

/-- Low-`E₀` small-`F₁` shell bound: when `(K_w B : ℝ) * (E₀ : ℝ) ≤ 8 * X₀ * Y₀ / (log B)^7`,
    plugging `card_yFiberFoldedDiv_dyadic_smallF1_le` directly into `card_s5Triples_dyadic_le`
    gives `O(B / (log B)^4)` per `(X₀, Y₀, E₀)` shell! -/
private lemma card_folded_shell_XYE_smallF1_lowE_le {B : ℝ} (hB_large : Real.exp 32 ≤ B)
    {X₀ Y₀ E₀ : ℕ} (hX₀ : 1 ≤ X₀) (hY₀ : 1 ≤ Y₀) (hE₀ : 1 ≤ E₀)
    (hX_B : (X₀ : ℝ) ≤ 2 * B)
    (hlowE : (K_w B : ℝ) * (E₀ : ℝ) ≤
      (8 * (X₀ : ℝ) * (Y₀ : ℝ)) / (Real.log B) ^ 7) :
    (((foldedShellXYE B X₀ Y₀ E₀).filter fun t =>
        (F1Int t.1 t.2.1).natAbs ≤
          K_w B * Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)).card : ℝ) ≤
      (8000 * s5DyadicConst + 15552000) * B / (Real.log B) ^ 4 := by
  have hs5_pos : 0 < s5DyadicConst := s5DyadicConst_pos
  let L := Real.log B
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have hL_pos : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hB_ge_512 : (512 : ℝ) ≤ B := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  let B_nat := Nat.floor B
  have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hBnat_pos : 1 ≤ B_nat := Nat.floor_pos.mpr (by linarith)
  let K_Z := Nat.log 2 B_nat
  let K_A := Nat.log 2 (2 * B_nat)
  let S_sm := (foldedShellXYE B X₀ Y₀ E₀).filter fun t =>
    (F1Int t.1 t.2.1).natAbs ≤ K_w B * Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
  let Sh5 (k j : ℕ) := S_sm.filter fun t =>
    2 ^ k ≤ MaxNorm2 t.2.2 ∧ MaxNorm2 t.2.2 < 2 * 2 ^ k ∧
    2 ^ j ≤ (sQuad t.2.2 t.1).natAbs / Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) ∧
    (sQuad t.2.2 t.1).natAbs / Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) < 2 * 2 ^ j
  let KJ_all := (Finset.range (K_Z + 1)) ×ˢ (Finset.range (K_A + 1))
  have hcov : S_sm ⊆ KJ_all.biUnion (fun kj => Sh5 kj.1 kj.2) := by
    intro t ht
    obtain ⟨ht_sh, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht_op, _, _, _, _, _, _, _, _⟩ := Finset.mem_filter.mp ht_sh
    obtain ⟨⟨hx, hy, hz, hF1, hnsq⟩, hH_r⟩ := mem_openTriplesFinset_iff.mp ht_op
    have hH : chartHeightNat t.1 t.2.1 t.2.2 ≤ B_nat := Nat.le_floor hH_r
    have hz_pos := hz.maxNorm2_pos
    have hz_le_B : MaxNorm2 t.2.2 ≤ B_nat := by
      have hp := prod_maxNorm2_le_chartHeightNat (x := t.1) (y := t.2.1) (z := t.2.2) hF1
      have h1 : MaxNorm2 t.2.2 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by
        calc MaxNorm2 t.2.2 = 1 * 1 * (1 * MaxNorm2 t.2.2) := by ring
          _ ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2 * MaxNorm2 t.2.2) :=
              Nat.mul_le_mul (Nat.mul_le_mul hx.maxNorm2_pos hy.maxNorm2_pos)
                (Nat.mul_le_mul hz_pos le_rfl)
          _ = MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by ring
      exact h1.trans (hp.trans hH)
    let e := Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
    let a' := (sQuad t.2.2 t.1).natAbs / e
    have he_dvd : e ∣ (sQuad t.2.2 t.1).natAbs := by
      have hgcd := gcd_F1Int_F2Int_eq_sQuad_left (z := t.2.2) hx.1 hy.1
      change e = Int.gcd (F1Int t.1 t.2.1) (sQuad t.2.2 t.1) at hgcd
      rw [hgcd]; exact Nat.gcd_dvd_right _ _
    have hsx : sQuad t.2.2 t.1 ≠ 0 := sQuad_ne_zero_of_not_isSquare hx.ne_zero hnsq
    have ha'_pos : 1 ≤ a' :=
      Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hsx) he_dvd)
        (gcd_and_F1Int_le_two_chartHeightNat hz hF1).1
    have ha'_le : a' ≤ 2 * B_nat := by
      have hbez := sQuad_div_gcd_mul_sq_maxNorm2_right_le (z := t.2.2) hx.1 hy.1 hF1
      change a' * (MaxNorm2 t.2.1) ^ 2 * MaxNorm2 t.2.2 ≤ 2 * chartHeightNat t.1 t.2.1 t.2.2 at hbez
      have hy2_pos : 1 ≤ (MaxNorm2 t.2.1) ^ 2 * MaxNorm2 t.2.2 :=
        Nat.mul_pos (Nat.one_le_pow 2 _ hy.maxNorm2_pos) hz_pos
      calc a' = a' * 1 := (mul_one _).symm
        _ ≤ a' * ((MaxNorm2 t.2.1) ^ 2 * MaxNorm2 t.2.2) := Nat.mul_le_mul_left a' hy2_pos
        _ = a' * (MaxNorm2 t.2.1) ^ 2 * MaxNorm2 t.2.2 := by ring
        _ ≤ 2 * chartHeightNat t.1 t.2.1 t.2.2 := hbez
        _ ≤ 2 * B_nat := Nat.mul_le_mul_left 2 hH
    let k := Nat.log 2 (MaxNorm2 t.2.2)
    let j := Nat.log 2 a'
    have hk_hi : MaxNorm2 t.2.2 < 2 * 2 ^ k := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (MaxNorm2 t.2.2)
      rwa [pow_succ, mul_comm] at this
    have hj_hi : a' < 2 * 2 ^ j := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a'
      rwa [pow_succ, mul_comm] at this
    exact Finset.mem_biUnion.mpr ⟨(k, j),
      Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hz_le_B)),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) ha'_le))⟩,
      Finset.mem_filter.mpr ⟨ht, Nat.pow_log_le_self 2 (by omega), hk_hi,
        Nat.pow_log_le_self 2 (by omega), hj_hi⟩⟩
  have hkj_pt : ∀ kj ∈ KJ_all,
      ((Sh5 kj.1 kj.2).card : ℝ) ≤ (320 * s5DyadicConst + 622080) * B / L ^ 6 := by
    intro ⟨k, j⟩ hkj
    let Z₀ : ℕ := 2 ^ k
    let A₀ : ℕ := 2 ^ j
    have hZ₀ : 1 ≤ Z₀ := Nat.one_le_pow k 2 (by norm_num)
    have hA₀ : 1 ≤ A₀ := Nat.one_le_pow j 2 (by norm_num)
    have hZ_B : (Z₀ : ℝ) ≤ 2 * B := by
      have hk_le : k ≤ K_Z := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hkj).1)
      have h1 : Z₀ ≤ B_nat :=
        (Nat.pow_le_pow_right (by norm_num) hk_le).trans (Nat.pow_log_le_self 2 (by omega))
      linarith [show (Z₀ : ℝ) ≤ (B_nat : ℝ) by exact_mod_cast h1]
    by_cases hne : (Sh5 k j).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      obtain ⟨ht₀_sm, _, hz₀_hi, _, _⟩ := Finset.mem_filter.mp ht₀
      obtain ⟨ht₀_sh, _⟩ := Finset.mem_filter.mp ht₀_sm
      obtain ⟨_, _, hz₀_cut, _, _, _, _, _, _⟩ := Finset.mem_filter.mp ht₀_sh
      have hZ_large : 16 * L ^ 160 ≤ (Z₀ : ℝ) := by
        have hnat : Z_cut B + 1 ≤ 2 * Z₀ := by omega
        have hfl : 32 * L ^ 160 < (Z_cut B : ℝ) + 1 := Nat.lt_floor_add_one _
        have hc : (Z_cut B : ℝ) + 1 ≤ 2 * (Z₀ : ℝ) := by exact_mod_cast hnat
        linarith
      let Y_fib (s : (ℤ × ℤ) × (ℤ × ℤ) × ℕ) : Finset (ℤ × ℤ) :=
        (yFiberFoldedDiv s.1 s.2.1 B_nat s.2.2).filter
          (fun y => Y₀ ≤ MaxNorm2 y ∧ MaxNorm2 y < 2 * Y₀ ∧
            (F1Int s.1 y).natAbs ≤ K_w B * s.2.2)
      have hfib_sub :
          Sh5 k j ⊆ (s5Triples X₀ Z₀ E₀ A₀).biUnion
            (fun s => (Y_fib s).image (fun y => (s.1, (y, s.2.1)))) := by
        intro t ht
        obtain ⟨ht_sm, hz_lo, hz_hi, ha_lo, ha_hi⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht_sh, hf1_le⟩ := Finset.mem_filter.mp ht_sm
        obtain ⟨ht_op, hxy_le, _, hx_lo, hx_hi, hy_lo, hy_hi, he_lo, he_hi⟩ :=
          Finset.mem_filter.mp ht_sh
        obtain ⟨⟨hx, hy, hz, hF1, hnsq⟩, hH_r⟩ := mem_openTriplesFinset_iff.mp ht_op
        have hH : chartHeightNat t.1 t.2.1 t.2.2 ≤ B_nat := Nat.le_floor hH_r
        let e := Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
        have he_dvd : e ∣ (sQuad t.2.2 t.1).natAbs := by
          have hgcd := gcd_F1Int_F2Int_eq_sQuad_left (z := t.2.2) hx.1 hy.1
          change e = Int.gcd (F1Int t.1 t.2.1) (sQuad t.2.2 t.1) at hgcd
          rw [hgcd]; exact Nat.gcd_dvd_right _ _
        have hx_box : t.1 ∈ intBox2 (2 * X₀) := mem_intBox2_iff.mpr hx_hi.le
        have hz_box : t.2.2 ∈ intBox2 (2 * Z₀) := mem_intBox2_iff.mpr hz_hi.le
        have hy_box : t.2.1 ∈ intBox2 B_nat := by
          refine mem_intBox2_iff.mpr ?_
          have hp := prod_maxNorm2_le_chartHeightNat (x := t.1) (y := t.2.1) (z := t.2.2) hF1
          have h1 : MaxNorm2 t.2.1 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by
            calc MaxNorm2 t.2.1 = (1 * MaxNorm2 t.2.1) * 1 := by ring
              _ ≤ (MaxNorm2 t.1 * MaxNorm2 t.2.1) * (MaxNorm2 t.2.2) ^ 2 :=
                  Nat.mul_le_mul (Nat.mul_le_mul hx.maxNorm2_pos le_rfl)
                    (Nat.one_le_pow 2 _ hz.maxNorm2_pos)
          exact h1.trans (hp.trans hH)
        have hs5_mem : (t.1, (t.2.2, e)) ∈ s5Triples X₀ Z₀ E₀ A₀ :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hx_box, hx, hx_lo, hx_hi⟩,
               Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hz_box, hz, hnsq, hz_lo, hz_hi⟩,
                 Finset.mem_Ico.mpr ⟨he_lo, he_hi⟩⟩⟩,
             he_dvd, ha_lo, ha_hi⟩
        have hy_mem : t.2.1 ∈ Y_fib (t.1, (t.2.2, e)) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hy_box, hy, hxy_le, hF1, rfl, hH⟩, hy_lo, hy_hi, hf1_le⟩
        exact Finset.mem_biUnion.mpr ⟨(t.1, (t.2.2, e)), hs5_mem,
          Finset.mem_image.mpr ⟨t.2.1, hy_mem, by cases t with | mk x yz => cases yz; rfl⟩⟩
      let M_sm : ℝ := min
        ((8 * (K_w B : ℝ) * B) / ((A₀ : ℝ) * (X₀ : ℝ) * (Y₀ : ℝ) * (Z₀ : ℝ)))
        ((12 * B) / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2))
      have hMsm_nn : 0 ≤ M_sm := le_min (by positivity) (by positivity)
      have hfib_card : ∀ s ∈ s5Triples X₀ Z₀ E₀ A₀, ((Y_fib s).card : ℝ) ≤ M_sm := by
        intro s hs
        obtain ⟨hs_prod, he_dvd, ha_lo, _⟩ := Finset.mem_filter.mp hs
        have hx_f := (Finset.mem_product.mp hs_prod).1
        have hz_f := (Finset.mem_product.mp (Finset.mem_product.mp hs_prod).2).1
        obtain ⟨_, hx_can, hx_lo, _⟩ := Finset.mem_filter.mp hx_f
        obtain ⟨_, hz_can, hnsq, hz_lo, _⟩ := Finset.mem_filter.mp hz_f
        have hsx : sQuad s.2.1 s.1 ≠ 0 := sQuad_ne_zero_of_not_isSquare hx_can.ne_zero hnsq
        obtain ⟨_, hsm2⟩ := card_yFiberFoldedDiv_dyadic_smallF1_le hx_can hz_can hsx he_dvd hY₀
          (B_nat := B_nat) (K_w := K_w B)
        obtain ⟨_, hstd2, _⟩ := card_yFiberFoldedDiv_dyadic_le hx_can hz_can hsx he_dvd hY₀
          (B_nat := B_nat)
        refine le_min ?_ ?_
        · refine hsm2.trans ?_
          have hnum : 8 * (K_w B : ℝ) * (B_nat : ℝ) ≤ 8 * (K_w B : ℝ) * B :=
            mul_le_mul_of_nonneg_left hBnat_le (by positivity)
          have hden : (A₀ : ℝ) * (X₀ : ℝ) * (Y₀ : ℝ) * (Z₀ : ℝ) ≤
              (((sQuad s.2.1 s.1).natAbs / s.2.2 : ℕ) : ℝ) *
                (MaxNorm2 s.1 : ℝ) * (Y₀ : ℝ) * (MaxNorm2 s.2.1 : ℝ) := by
            have : A₀ * X₀ * Y₀ * Z₀ ≤
                ((sQuad s.2.1 s.1).natAbs / s.2.2) * MaxNorm2 s.1 * Y₀ * MaxNorm2 s.2.1 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha_lo hx_lo) le_rfl) hz_lo
            exact_mod_cast this
          have hden_pos : 0 < (A₀ : ℝ) * (X₀ : ℝ) * (Y₀ : ℝ) * (Z₀ : ℝ) := by positivity
          exact (div_le_div_of_nonneg_right hnum (le_trans hden_pos.le hden)).trans
            (div_le_div_of_nonneg_left (by positivity) hden_pos hden)
        · have hsub_fib : Y_fib s ⊆
              (yFiberFoldedDiv s.1 s.2.1 B_nat s.2.2).filter
                (fun y => Y₀ ≤ MaxNorm2 y ∧ MaxNorm2 y < 2 * Y₀) := fun y hy => by
            obtain ⟨hy1, hy2, hy3, _⟩ := Finset.mem_filter.mp hy
            exact Finset.mem_filter.mpr ⟨hy1, hy2, hy3⟩
          have hc_sub : ((Y_fib s).card : ℝ) ≤ _ :=
            (show ((Y_fib s).card : ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hsub_fib).trans
              hstd2
          refine hc_sub.trans ?_
          have hnum : 12 * (B_nat : ℝ) ≤ 12 * B := by linarith
          have hden : (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2 ≤
              (MaxNorm2 s.1 : ℝ) ^ 2 * (MaxNorm2 s.2.1 : ℝ) ^ 2 :=
            mul_le_mul
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hx_lo) 2)
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hz_lo) 2)
              (sq_nonneg _) (sq_nonneg _)
          have hden_pos : 0 < (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2 := by positivity
          exact (div_le_div_of_nonneg_right hnum (le_trans hden_pos.le hden)).trans
            (div_le_div_of_nonneg_left (by positivity) hden_pos hden)
      have hcard_prod :
          ((Sh5 k j).card : ℝ) ≤ ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) * M_sm := by
        have hnat : (Sh5 k j).card ≤ ∑ s ∈ s5Triples X₀ Z₀ E₀ A₀, (Y_fib s).card :=
          (Finset.card_le_card hfib_sub).trans
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
        calc ((Sh5 k j).card : ℝ)
            ≤ ∑ s ∈ s5Triples X₀ Z₀ E₀ A₀, ((Y_fib s).card : ℝ) := by exact_mod_cast hnat
          _ ≤ ∑ _s ∈ s5Triples X₀ Z₀ E₀ A₀, M_sm := Finset.sum_le_sum hfib_card
          _ = ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) * M_sm := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hEA_le : E₀ * A₀ ≤ 16 * X₀ ^ 2 * Z₀ := by
        by_contra hgt
        have hemp := s5Triples_eq_empty_of_gt (Nat.lt_of_not_le hgt)
        rw [hemp, Finset.biUnion_empty, Finset.subset_empty] at hfib_sub
        rw [hfib_sub] at ht₀; simp at ht₀
      have hs5 := card_s5Triples_dyadic_le hB_large hX₀ hZ₀ hE₀ hA₀ hX_B hZ_B hZ_large
      have hlog_u5 :
          1 + Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1) ≤
            5 * L := by
        have hU_B4 : max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1 ≤ B ^ 4 := by
          have hEA1 : (1 : ℝ) ≤ (E₀ : ℝ) * (A₀ : ℝ) := by exact_mod_cast Nat.mul_pos hE₀ hA₀
          have h1 : (32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ)) ≤ B ^ 4 := by
            calc (32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))
                ≤ (32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / 1 :=
                  div_le_div_of_nonneg_left (by positivity) zero_lt_one hEA1
              _ ≤ 32 * (2 * B) ^ 2 * (2 * B) := by
                  rw [div_one]
                  have hX2 : (X₀ : ℝ) ^ 2 ≤ (2 * B) ^ 2 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg X₀) hX_B 2
                  have hXZ := mul_le_mul hX2 hZ_B (Nat.cast_nonneg Z₀) (by positivity)
                  linarith
              _ = 256 * B ^ 3 := by ring
              _ ≤ B * B ^ 3 :=
                  mul_le_mul_of_nonneg_right (by linarith : (256 : ℝ) ≤ B) (pow_nonneg hB_pos.le 3)
              _ = B ^ 4 := by ring
          exact max_le h1 (one_le_pow₀ (by linarith : (1 : ℝ) ≤ B))
        have h1 : Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1) ≤
            4 * L := by
          calc _ ≤ Real.log (B ^ 4) :=
                Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hU_B4
            _ = 4 * L := by dsimp [L]; rw [Real.log_pow]; norm_num
        linarith
      have hX_pos : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀
      have hY_pos : (0 : ℝ) < (Y₀ : ℝ) := by exact_mod_cast hY₀
      have hZ_pos : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast hZ₀
      have hA_pos : (0 : ℝ) < (A₀ : ℝ) := by exact_mod_cast hA₀
      have hmain_part :
          (s5DyadicConst *
            (1 + Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1)) *
            (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) * M_sm ≤
          320 * s5DyadicConst * B / L ^ 6 := by
        have hM1 : M_sm ≤ (8 * (K_w B : ℝ) * B) / ((A₀ : ℝ) * (X₀ : ℝ) * (Y₀ : ℝ) * (Z₀ : ℝ)) :=
          min_le_left _ _
        have hrat : ((K_w B : ℝ) * (E₀ : ℝ)) / ((X₀ : ℝ) * (Y₀ : ℝ)) ≤ 8 / L ^ 7 :=
          (div_le_iff₀ (mul_pos hX_pos hY_pos)).mpr (by
            calc (K_w B : ℝ) * (E₀ : ℝ)
                ≤ (8 * (X₀ : ℝ) * (Y₀ : ℝ)) / L ^ 7 := hlowE
              _ = (8 / L ^ 7) * ((X₀ : ℝ) * (Y₀ : ℝ)) := by ring)
        calc (s5DyadicConst *
                (1 + Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ))) 1)) *
                (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) * M_sm
            ≤ (s5DyadicConst * (5 * L) * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) *
                ((8 * (K_w B : ℝ) * B) / ((A₀ : ℝ) * (X₀ : ℝ) * (Y₀ : ℝ) * (Z₀ : ℝ))) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hlog_u5 hs5_pos.le)
                      (Nat.cast_nonneg E₀))
                    (Nat.cast_nonneg A₀))
                  (Nat.cast_nonneg Z₀))
                hM1 hMsm_nn (by positivity)
          _ = (40 * s5DyadicConst * L * B) *
                (((K_w B : ℝ) * (E₀ : ℝ)) / ((X₀ : ℝ) * (Y₀ : ℝ))) *
                (((A₀ : ℝ) * (Z₀ : ℝ)) / ((A₀ : ℝ) * (Z₀ : ℝ))) := by ring
          _ = (40 * s5DyadicConst * L * B) *
                (((K_w B : ℝ) * (E₀ : ℝ)) / ((X₀ : ℝ) * (Y₀ : ℝ))) := by
              rw [div_self (by positivity), mul_one]
          _ ≤ (40 * s5DyadicConst * L * B) * (8 / L ^ 7) :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
          _ = ((320 * s5DyadicConst * B) * L) / ((L ^ 6) * L) := by
              rw [mul_div_assoc']; refine congrArg₂ (· / ·) (by ring) (by ring)
          _ = 320 * s5DyadicConst * B / L ^ 6 :=
              mul_div_mul_right _ _ hL_pos.ne'
      have hbd_part :
          (51840 * L ^ 2 * ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ)) * M_sm ≤
          622080 * B / L ^ 6 := by
        have hmin_XZ : ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 ≤ (X₀ : ℝ) * (Z₀ : ℝ) := by
          have : (min X₀ Z₀) ^ 2 ≤ X₀ * Z₀ := by
            rw [sq]; exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
          exact_mod_cast this
        have hmin_EA : ((min E₀ A₀ : ℕ) : ℝ) ≤ 4 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ) := by
          have h1 : (min E₀ A₀) ^ 2 ≤ 16 * X₀ ^ 2 * Z₀ := by
            rw [sq]; exact (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans hEA_le
          have hc : ((min E₀ A₀ : ℕ) : ℝ) ^ 2 ≤ (4 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) ^ 2 := by
            calc ((min E₀ A₀ : ℕ) : ℝ) ^ 2
                ≤ ((16 * X₀ ^ 2 * Z₀ : ℕ) : ℝ) := by exact_mod_cast h1
              _ = (4 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg Z₀)]
                  push_cast; ring
          have hsq := Real.sqrt_le_sqrt hc
          rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)] at hsq
          exact hsq
        have hM2 : M_sm ≤ (12 * B) / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := min_le_right _ _
        have hsZ_ge : 4 * L ^ 8 ≤ Real.sqrt (Z₀ : ℝ) := by
          have hsq : (4 * L ^ 8) ^ 2 ≤ (Z₀ : ℝ) := by
            have : L ^ 16 ≤ L ^ 160 := pow_le_pow_right₀ hL1 (by omega)
            calc (4 * L ^ 8) ^ 2 = 16 * L ^ 16 := by ring
              _ ≤ 16 * L ^ 160 := by linarith
              _ ≤ (Z₀ : ℝ) := hZ_large
          have h := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity)] at h
        calc (51840 * L ^ 2 * ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ)) * M_sm
            ≤ (51840 * L ^ 2 * ((X₀ : ℝ) * (Z₀ : ℝ)) *
                (4 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ))) *
              ((12 * B) / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) :=
              mul_le_mul
                (mul_le_mul
                  (mul_le_mul_of_nonneg_left hmin_XZ (by positivity))
                  hmin_EA (Nat.cast_nonneg _) (by positivity))
                hM2 hMsm_nn (by positivity)
          _ = ((2488320 * L ^ 2 * B) * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) * Real.sqrt (Z₀ : ℝ))) /
                (Real.sqrt (Z₀ : ℝ) * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) * Real.sqrt (Z₀ : ℝ))) := by
              have hz_sq : (Z₀ : ℝ) ^ 2 = (Z₀ : ℝ) * (Real.sqrt (Z₀ : ℝ)) ^ 2 := by
                rw [Real.sq_sqrt hZ_pos.le, sq]
              rw [hz_sq]; ring
          _ = (2488320 * L ^ 2 * B) / Real.sqrt (Z₀ : ℝ) :=
              mul_div_mul_right _ _ (by positivity)
          _ ≤ (2488320 * L ^ 2 * B) / (4 * L ^ 8) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsZ_ge
          _ = ((622080 * B) * (4 * L ^ 2)) / ((L ^ 6) * (4 * L ^ 2)) := by
              refine congrArg₂ (· / ·) (by ring) (by ring)
          _ = 622080 * B / L ^ 6 := mul_div_mul_right _ _ (by positivity)
      calc ((Sh5 k j).card : ℝ)
          ≤ ((s5Triples X₀ Z₀ E₀ A₀).card : ℝ) * M_sm := hcard_prod
        _ ≤ _ := mul_le_mul_of_nonneg_right hs5 hMsm_nn
        _ ≤ 320 * s5DyadicConst * B / L ^ 6 + 622080 * B / L ^ 6 := by
            rw [add_mul]; exact add_le_add hmain_part hbd_part
        _ = (320 * s5DyadicConst + 622080) * B / L ^ 6 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hKJ_card : (KJ_all.card : ℝ) ≤ 25 * L ^ 2 := by
    dsimp [KJ_all]; rw [Finset.card_product, Nat.cast_mul, Finset.card_range, Finset.card_range]
    have h1 : ((K_Z + 1 : ℕ) : ℝ) ≤ 5 * L :=
      nat_log2_succ_le_five_log hB_large hBnat_pos (by linarith)
    have h2 : ((K_A + 1 : ℕ) : ℝ) ≤ 5 * L :=
      nat_log2_succ_le_five_log hB_large (by omega) (by push_cast; linarith)
    calc ((K_Z + 1 : ℕ) : ℝ) * ((K_A + 1 : ℕ) : ℝ)
        ≤ (5 * L) * (5 * L) := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = 25 * L ^ 2 := by ring
  have hnat : S_sm.card ≤ ∑ kj ∈ KJ_all, (Sh5 kj.1 kj.2).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc (S_sm.card : ℝ)
      ≤ ∑ kj ∈ KJ_all, ((Sh5 kj.1 kj.2).card : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ _kj ∈ KJ_all, (320 * s5DyadicConst + 622080) * B / L ^ 6 :=
        Finset.sum_le_sum hkj_pt
    _ = (KJ_all.card : ℝ) * ((320 * s5DyadicConst + 622080) * B / L ^ 6) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (25 * L ^ 2) * ((320 * s5DyadicConst + 622080) * B / L ^ 6) :=
        mul_le_mul_of_nonneg_right hKJ_card (by positivity)
    _ = (((8000 * s5DyadicConst + 15552000) * B) * L ^ 2) / ((L ^ 4) * L ^ 2) := by
        rw [mul_div_assoc']; refine congrArg₂ (· / ·) (by ring) (by ring)
    _ = (8000 * s5DyadicConst + 15552000) * B / L ^ 4 :=
        mul_div_mul_right _ _ (pow_ne_zero 2 hL_pos.ne')

/-- **Shaving 4 (`SmallF1`)**: folded large-`Z` triples with
    `|F₁(x, y)| ≤ K_w B · gcd(F₁(x, y), F₂(x, y, z))` contribute
    `O(B (log B)² (log log B)) ≤ C B (log B)² (log log B)²`. -/
theorem card_small_f1_folded_le :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, Real.exp 32 ≤ B →
      (((openTriplesFinset B).filter fun t =>
          MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
          Z_cut B < MaxNorm2 t.2.2 ∧
          (F1Int t.1 t.2.1).natAbs ≤
            K_w B * Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)).card : ℝ) ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  let C_sm : ℝ := 3400 * foldedShellXYEConst + 125 * (8000 * s5DyadicConst + 15552000)
  have hC_pos : 0 < C_sm := by
    dsimp [C_sm]; have := foldedShellXYEConst_pos; have := s5DyadicConst_pos; positivity
  refine ⟨C_sm, hC_pos, ?_⟩
  intro B hB_large
  have hs5_pos : 0 < s5DyadicConst := s5DyadicConst_pos
  have hf_pos : 0 < foldedShellXYEConst := foldedShellXYEConst_pos
  let L := Real.log B
  let LL := Real.log L
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have hL_pos : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLL_ge1 : 1 ≤ LL := by
    dsimp [LL]
    have hexp1 : Real.exp 1 ≤ L := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹) hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm
      have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      have : Real.exp 1 ≤ 4 := by rw [hsq]; nlinarith
      linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp1
  have hKw_pos : 1 ≤ K_w B := by
    unfold K_w
    refine Nat.floor_pos.mpr ?_
    exact one_le_pow₀ hL1
  have hKw_r_pos : (0 : ℝ) < (K_w B : ℝ) := by exact_mod_cast hKw_pos
  let B_nat := Nat.floor B
  have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hBnat_pos : 1 ≤ B_nat := Nat.floor_pos.mpr (by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith)
  let K_B := Nat.log 2 B_nat
  let K_E := Nat.log 2 (2 * B_nat)
  let MXY := (Finset.range (K_B + 1)) ×ˢ (Finset.range (K_B + 1))
  let A_cut (xy : ℕ × ℕ) : ℝ :=
    (8 * ((2 : ℝ) ^ xy.1) * ((2 : ℝ) ^ xy.2)) / ((K_w B : ℝ) * L ^ 7)
  let ME_hi (xy : ℕ × ℕ) := (Finset.range (K_E + 1)).filter
    (fun me => A_cut xy ≤ (2 : ℝ) ^ me ∧ (2 : ℝ) ^ me ≤ A_cut xy * L ^ 67)
  let ME_lo (xy : ℕ × ℕ) := (Finset.range (K_E + 1)).filter
    (fun me => (2 : ℝ) ^ me ≤ A_cut xy)
  let Idx_hi := MXY.sigma ME_hi
  let Idx_lo := MXY.sigma ME_lo
  let Sh_f1 (X₀ Y₀ E₀ : ℕ) := (foldedShellXYE B X₀ Y₀ E₀).filter fun t =>
    (F1Int t.1 t.2.1).natAbs ≤ K_w B * Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
  let S_target := (openTriplesFinset B).filter fun t =>
    MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧ Z_cut B < MaxNorm2 t.2.2 ∧
    (F1Int t.1 t.2.1).natAbs ≤ K_w B * Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
  have hcov : S_target ⊆
      (Idx_hi.biUnion (fun p => Sh_f1 (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2))) ∪
      (Idx_lo.biUnion (fun p => Sh_f1 (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2))) := by
    intro t ht
    obtain ⟨ht_op, hxy, hz_cut, hf1⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmx_r, hmy_r, hme_r, hx_lo, hx_hi, hy_lo, hy_hi, he_lo, he_hi⟩ :=
      openTriple_mem_dyadic_XYE hB_pos ht_op
    let mx := Nat.log 2 (MaxNorm2 t.1)
    let my := Nat.log 2 (MaxNorm2 t.2.1)
    let me := Nat.log 2 (Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2))
    have hsh_mem : t ∈ Sh_f1 (2 ^ mx) (2 ^ my) (2 ^ me) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨ht_op, hxy, hz_cut, hx_lo, hx_hi, hy_lo, hy_hi, he_lo, he_hi⟩,
         hf1⟩
    have hmxy : (mx, my) ∈ MXY := Finset.mem_product.mpr ⟨hmx_r, hmy_r⟩
    have he_8XY : (2 : ℝ) ^ me ≤ 8 * ((2 : ℝ) ^ mx) * ((2 : ℝ) ^ my) := by
      obtain ⟨⟨_, _, hz, hF1, _⟩, _⟩ := mem_openTriplesFinset_iff.mp ht_op
      have he_F1 := (gcd_and_F1Int_le_two_chartHeightNat hz hF1).2.1
      have hnat : 2 ^ me ≤ 2 * ((2 * 2 ^ mx) * (2 * 2 ^ my)) :=
        (he_lo.trans he_F1).trans
          ((natAbs_F1Int_le_two_mul t.1 t.2.1).trans
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hx_hi.le hy_hi.le)))
      have hc : ((2 ^ me : ℕ) : ℝ) ≤ ((2 * ((2 * 2 ^ mx) * (2 * 2 ^ my)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hc; linarith
    rw [Finset.mem_union]
    by_cases hle : (2 : ℝ) ^ me ≤ A_cut (mx, my)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨⟨(mx, my), me⟩,
        Finset.mem_sigma.mpr ⟨hmxy, Finset.mem_filter.mpr ⟨hme_r, hle⟩⟩, hsh_mem⟩)
    · refine Or.inl (Finset.mem_biUnion.mpr ⟨⟨(mx, my), me⟩,
        Finset.mem_sigma.mpr ⟨hmxy, Finset.mem_filter.mpr ⟨hme_r, le_of_not_ge hle, ?_⟩⟩,
        hsh_mem⟩)
      have hKw_L60 : (K_w B : ℝ) ≤ L ^ 60 := Nat.floor_le (by positivity)
      have hrat : 8 * ((2 : ℝ) ^ mx) * ((2 : ℝ) ^ my) ≤ A_cut (mx, my) * L ^ 67 := by
        dsimp [A_cut]
        have hden_pos : 0 < (K_w B : ℝ) * L ^ 7 := by positivity
        have h1 : (K_w B : ℝ) * L ^ 7 ≤ L ^ 67 := by
          calc (K_w B : ℝ) * L ^ 7 ≤ L ^ 60 * L ^ 7 :=
                mul_le_mul_of_nonneg_right hKw_L60 (by positivity)
            _ = L ^ 67 := by ring
        calc 8 * ((2 : ℝ) ^ mx) * ((2 : ℝ) ^ my)
            = ((8 * ((2 : ℝ) ^ mx) * ((2 : ℝ) ^ my)) / ((K_w B : ℝ) * L ^ 7)) *
                ((K_w B : ℝ) * L ^ 7) := (div_mul_cancel₀ _ hden_pos.ne').symm
          _ ≤ ((8 * ((2 : ℝ) ^ mx) * ((2 : ℝ) ^ my)) / ((K_w B : ℝ) * L ^ 7)) * L ^ 67 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      exact he_8XY.trans hrat
  have hMXY_card : (MXY.card : ℝ) ≤ 25 * L ^ 2 := by
    dsimp [MXY]; rw [Finset.card_product, Nat.cast_mul, Finset.card_range]
    have h1 := nat_log2_succ_le_five_log hB_large hBnat_pos (by linarith)
    calc ((K_B + 1 : ℕ) : ℝ) * ((K_B + 1 : ℕ) : ℝ)
        ≤ (5 * L) * (5 * L) := mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
      _ = 25 * L ^ 2 := by ring
  -- High-E₀ contribution
  have hhi_card : (Idx_hi.card : ℝ) ≤ 3400 * L ^ 2 * LL ^ 2 := by
    have hme_hi : ∀ xy : ℕ × ℕ, ((ME_hi xy).card : ℝ) ≤ 136 * LL ^ 2 := by
      intro xy
      have hA_pos : 0 < A_cut xy := by dsimp [A_cut]; positivity
      have h1 := card_dyadic_ratio_filter_le K_E hA_pos
        (one_le_pow₀ hL1 (n := 67))
      change ((ME_hi xy).card : ℝ) ≤ 2 * Real.log (L ^ 67) + 1 at h1
      rw [Real.log_pow] at h1
      change ((ME_hi xy).card : ℝ) ≤ 2 * (67 * LL) + 1 at h1
      nlinarith
    dsimp [Idx_hi]; rw [Finset.card_sigma, Nat.cast_sum]
    calc (∑ xy ∈ MXY, ((ME_hi xy).card : ℝ))
        ≤ ∑ _xy ∈ MXY, 136 * LL ^ 2 := Finset.sum_le_sum fun xy _ => hme_hi xy
      _ = (MXY.card : ℝ) * (136 * LL ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (25 * L ^ 2) * (136 * LL ^ 2) :=
          mul_le_mul_of_nonneg_right hMXY_card (by positivity)
      _ = 3400 * L ^ 2 * LL ^ 2 := by ring
  have hhi_pt : ∀ p ∈ Idx_hi,
      ((Sh_f1 (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2)).card : ℝ) ≤ foldedShellXYEConst * B := by
    intro p hp
    have hmx_r : p.1.1 < K_B + 1 :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp).1).1
    have hX_B : ((2 ^ p.1.1 : ℕ) : ℝ) ≤ 2 * B := by
      have hnat : 2 ^ p.1.1 ≤ B_nat :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ hmx_r)).trans
          (Nat.pow_log_le_self 2 (by omega))
      linarith [show ((2 ^ p.1.1 : ℕ) : ℝ) ≤ (B_nat : ℝ) by exact_mod_cast hnat]
    have hsub : Sh_f1 (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2) ⊆
        foldedShellXYE B (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2) := Finset.filter_subset _ _
    exact (show ((Sh_f1 _ _ _).card : ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hsub).trans
      (card_folded_shell_XYE_le hB_large
        (Nat.one_le_pow _ 2 (by norm_num))
        (Nat.one_le_pow _ 2 (by norm_num))
        (Nat.one_le_pow _ 2 (by norm_num)) hX_B)
  -- Low-E₀ contribution
  have hlo_card : (Idx_lo.card : ℝ) ≤ 125 * L ^ 3 := by
    have hKE : ((K_E + 1 : ℕ) : ℝ) ≤ 5 * L :=
      nat_log2_succ_le_five_log hB_large (by omega) (by push_cast; linarith)
    have hme_lo : ∀ xy : ℕ × ℕ, ((ME_lo xy).card : ℝ) ≤ 5 * L := fun xy =>
      (show ((ME_lo xy).card : ℝ) ≤ ((K_E + 1 : ℕ) : ℝ) by
        dsimp [ME_lo]
        have := Finset.card_le_card (Finset.filter_subset (fun me => (2 : ℝ) ^ me ≤ A_cut xy) (Finset.range (K_E + 1)))
        rw [Finset.card_range] at this
        exact_mod_cast this).trans hKE
    dsimp [Idx_lo]; rw [Finset.card_sigma, Nat.cast_sum]
    calc (∑ xy ∈ MXY, ((ME_lo xy).card : ℝ))
        ≤ ∑ _xy ∈ MXY, 5 * L := Finset.sum_le_sum fun xy _ => hme_lo xy
      _ = (MXY.card : ℝ) * (5 * L) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (25 * L ^ 2) * (5 * L) := mul_le_mul_of_nonneg_right hMXY_card (by positivity)
      _ = 125 * L ^ 3 := by ring
  have hlo_pt : ∀ p ∈ Idx_lo,
      ((Sh_f1 (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2)).card : ℝ) ≤
        (8000 * s5DyadicConst + 15552000) * B / L ^ 4 := by
    intro p hp
    obtain ⟨hmxy, hme⟩ := Finset.mem_sigma.mp hp
    have hmx_r : p.1.1 < K_B + 1 := Finset.mem_range.mp (Finset.mem_product.mp hmxy).1
    have hX_B : ((2 ^ p.1.1 : ℕ) : ℝ) ≤ 2 * B := by
      have hnat : 2 ^ p.1.1 ≤ B_nat :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ hmx_r)).trans
          (Nat.pow_log_le_self 2 (by omega))
      linarith [show ((2 ^ p.1.1 : ℕ) : ℝ) ≤ (B_nat : ℝ) by exact_mod_cast hnat]
    have hle_A : (2 : ℝ) ^ p.2 ≤ A_cut p.1 := (Finset.mem_filter.mp hme).2
    have hlowE : (K_w B : ℝ) * ((2 ^ p.2 : ℕ) : ℝ) ≤
        (8 * ((2 ^ p.1.1 : ℕ) : ℝ) * ((2 ^ p.1.2 : ℕ) : ℝ)) / L ^ 7 := by
      push_cast
      dsimp [A_cut] at hle_A
      calc (K_w B : ℝ) * (2 : ℝ) ^ p.2
          ≤ (K_w B : ℝ) * ((8 * ((2 : ℝ) ^ p.1.1) * ((2 : ℝ) ^ p.1.2)) / ((K_w B : ℝ) * L ^ 7)) :=
            mul_le_mul_of_nonneg_left hle_A hKw_r_pos.le
        _ = ((8 * ((2 : ℝ) ^ p.1.1) * ((2 : ℝ) ^ p.1.2)) * (K_w B : ℝ)) /
              ((L ^ 7) * (K_w B : ℝ)) := by rw [mul_div_assoc']; refine congrArg₂ (· / ·) (by ring) (by ring)
        _ = (8 * ((2 : ℝ) ^ p.1.1) * ((2 : ℝ) ^ p.1.2)) / L ^ 7 :=
            mul_div_mul_right _ _ hKw_r_pos.ne'
    exact card_folded_shell_XYE_smallF1_lowE_le hB_large
      (Nat.one_le_pow _ 2 (by norm_num))
      (Nat.one_le_pow _ 2 (by norm_num))
      (Nat.one_le_pow _ 2 (by norm_num)) hX_B hlowE
  have hnat : S_target.card ≤
      (∑ p ∈ Idx_hi, (Sh_f1 (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2)).card) +
      (∑ p ∈ Idx_lo, (Sh_f1 (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2)).card) :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  have hlo_total :
      (Idx_lo.card : ℝ) * ((8000 * s5DyadicConst + 15552000) * B / L ^ 4) ≤
      (125 * (8000 * s5DyadicConst + 15552000)) * B * L ^ 2 * LL ^ 2 := by
    have h1 : (Idx_lo.card : ℝ) * ((8000 * s5DyadicConst + 15552000) * B / L ^ 4) ≤
        125 * (8000 * s5DyadicConst + 15552000) * B := by
      have hL3_L4 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by omega)
      calc (Idx_lo.card : ℝ) * ((8000 * s5DyadicConst + 15552000) * B / L ^ 4)
          ≤ (125 * L ^ 3) * ((8000 * s5DyadicConst + 15552000) * B / L ^ 4) :=
            mul_le_mul_of_nonneg_right hlo_card (by positivity)
        _ = (125 * (8000 * s5DyadicConst + 15552000) * B) * (L ^ 3 / L ^ 4) := by ring
        _ ≤ (125 * (8000 * s5DyadicConst + 15552000) * B) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hL_pos 4)).mpr hL3_L4) (by positivity)
        _ = 125 * (8000 * s5DyadicConst + 15552000) * B := mul_one _
    have hL2LL2 : (1 : ℝ) ≤ L ^ 2 * LL ^ 2 := by
      simpa using mul_le_mul (one_le_pow₀ hL1 (n := 2)) (one_le_pow₀ hLL_ge1 (n := 2))
        zero_le_one (by positivity)
    calc _ ≤ (125 * (8000 * s5DyadicConst + 15552000) * B) * 1 := by rw [mul_one]; exact h1
      _ ≤ (125 * (8000 * s5DyadicConst + 15552000) * B) * (L ^ 2 * LL ^ 2) :=
          mul_le_mul_of_nonneg_left hL2LL2 (by positivity)
      _ = _ := by ring
  calc (S_target.card : ℝ)
      ≤ (∑ p ∈ Idx_hi, ((Sh_f1 (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2)).card : ℝ)) +
        (∑ p ∈ Idx_lo, ((Sh_f1 (2 ^ p.1.1) (2 ^ p.1.2) (2 ^ p.2)).card : ℝ)) := by
        exact_mod_cast hnat
    _ ≤ (∑ _p ∈ Idx_hi, foldedShellXYEConst * B) +
        (∑ _p ∈ Idx_lo, (8000 * s5DyadicConst + 15552000) * B / L ^ 4) :=
        add_le_add (Finset.sum_le_sum hhi_pt) (Finset.sum_le_sum hlo_pt)
    _ = (Idx_hi.card : ℝ) * (foldedShellXYEConst * B) +
        (Idx_lo.card : ℝ) * ((8000 * s5DyadicConst + 15552000) * B / L ^ 4) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ (3400 * L ^ 2 * LL ^ 2) * (foldedShellXYEConst * B) +
        (125 * (8000 * s5DyadicConst + 15552000)) * B * L ^ 2 * LL ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_right hhi_card (mul_nonneg hf_pos.le hB_pos.le))
          hlo_total
    _ = C_sm * B * L ^ 2 * LL ^ 2 := by dsimp [C_sm]; ring

end TruthMines.Results.FanoThreefold43Manin

end
