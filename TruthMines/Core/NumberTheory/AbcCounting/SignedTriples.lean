module

public import TruthMines.Core.NumberTheory.AbcCounting.RatioCount

/-!
# Signed primitive triples, common-divisor reduction, and individual/product radical sets

Shared signed-triple and common-divisor counting primitives built on `RatioCount` and consumed by
`AbcCounting`, `AbcDensity`, `PolynomialPowerFree`, `DihedralPoints`, `SphericalPoints`, and
`SquarefulTriples`:

* **Ordered signed zero-sum triples**: `Signed`, `Solution`, `Primitive`, `peak`, `productRad`,
  `unsigned`, 6-to-1 lifting bound `signed_card`, `SignedBound`, `RatioBound.signed`, and
  `signed_count`.
* **Individual and product radical sets**: Kane/Mazur individual-radical set `mazur` (`Restricted`,
  `mazur_finite`, `SignedBound.mazur_upper`), strict product-radical set `box` (`hits`,
  `box_finite`, `RatioBound.box_upper`, `count_image`, `power_upper`), and asymptotic absorption
  `power_gap`.
* **Common-divisor reduction**: `common`, `reduce`, `dilate`, `recover`, `primitive_reduce`,
  `peak_dilate`, and `radical_after_division`.
-/

@[expose] public noncomputable section

open Filter Real Finset
  TruthMines.Core.NumberTheory
  TruthMines.Core.NumberTheory.ABC.Effective

namespace TruthMines.Core.NumberTheory.AbcCounting

abbrev Signed := ℤ × ℤ × ℤ

def Solution (u : Signed) : Prop :=
  u.1 + u.2.1 + u.2.2 = 0 ∧ u.1 ≠ 0 ∧ u.2.1 ≠ 0 ∧ u.2.2 ≠ 0

def Primitive (u : Signed) : Prop :=
  Solution u ∧ Nat.Coprime u.1.natAbs u.2.1.natAbs

def peak (u : Signed) : ℕ := max u.1.natAbs (max u.2.1.natAbs u.2.2.natAbs)

def productRad (u : Signed) : ℕ := ABC.radical (u.1.natAbs * u.2.1.natAbs * u.2.2.natAbs)

def unsigned (u : Signed) : RawTriple :=
  let a := u.1.natAbs
  let b := u.2.1.natAbs
  let c := u.2.2.natAbs
  if a + b = c then (a, b, c) else if b + c = a then (b, c, a) else (a, c, b)

lemma magnitude_pos {u : Signed} (hu : Solution u) :
    0 < u.1.natAbs ∧ 0 < u.2.1.natAbs ∧ 0 < u.2.2.natAbs :=
  ⟨Int.natAbs_pos.mpr hu.2.1, Int.natAbs_pos.mpr hu.2.2.1, Int.natAbs_pos.mpr hu.2.2.2⟩

lemma peak_pos {u : Signed} (hu : Solution u) : 0 < peak u :=
  (magnitude_pos hu).1.trans_le (le_max_left _ _)

lemma unsigned_height {u : Signed} (hu : Solution u) : (unsigned u).2.2 = peak u := by
  obtain ⟨h, _, _, _⟩ := hu
  simp only [unsigned, peak]
  split_ifs <;> dsimp <;> omega

lemma unsigned_rad (u : Signed) : rad (unsigned u) = productRad u := by
  simp only [unsigned, rad, productRad]
  split_ifs <;> dsimp <;> congr 1 <;> ac_rfl

lemma unsigned_ok {u : Signed} (hu : Primitive u) : Admissible (unsigned u) := by
  obtain ⟨ha, hb, hc⟩ := magnitude_pos hu.1
  obtain ⟨⟨h, _, _, _⟩, hp⟩ := hu
  simp only [unsigned]
  split_ifs with h₁ h₂
  · exact ⟨ha, hb, h₁, hp⟩
  · refine ⟨hb, hc, h₂, ?_⟩
    have hp' := hp.symm
    rw [← h₂, Nat.coprime_self_add_right] at hp'
    exact hp'
  · have h₃ : u.1.natAbs + u.2.2.natAbs = u.2.1.natAbs := by omega
    rw [← h₃, Nat.coprime_self_add_right] at hp
    exact ⟨ha, hc, h₃, hp⟩

private def lifts (t : RawTriple) : Finset Signed :=
  let a : ℤ := t.1
  let b : ℤ := t.2.1
  let c : ℤ := t.2.2
  {(a, b, -c), (-a, -b, c), (-c, a, b), (c, -a, -b), (a, -c, b), (-a, c, -b)}

private lemma mem_lifts {u : Signed} (hu : Solution u) : u ∈ lifts (unsigned u) := by
  rcases u with ⟨x, y, z⟩
  simp only [Solution] at hu
  simp only [unsigned, lifts, mem_insert, mem_singleton, Prod.mk.injEq]
  split_ifs <;> dsimp
  · rcases le_total 0 x with hx | hx
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · refine Or.inr (Or.inr ?_)
    rcases le_total 0 y with hy | hy
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rcases le_total 0 x with hx | hx
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

private lemma card_lifts (t : RawTriple) : #(lifts t) ≤ 6 := by
  unfold lifts
  dsimp
  exact card_le_six

lemma signed_card (s : Finset Signed) (hs : ∀ u ∈ s, Solution u) :
    #s ≤ 6 * #(s.image unsigned) := by
  have h : s ⊆ (s.image unsigned).biUnion lifts := fun u hu =>
    mem_biUnion.mpr ⟨unsigned u, mem_image_of_mem _ hu, mem_lifts (hs u hu)⟩
  apply (card_le_card h).trans
  apply card_biUnion_le.trans
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun t _ => card_lifts t

def SignedBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X A : ℝ, 1 ≤ X → 0 < A →
    ∀ s : Finset Signed, (∀ t ∈ s, Primitive t ∧ (peak t : ℝ) ≤ X ∧
      (productRad t : ℝ) ≤ A * peak t) →
    (#s : ℝ) ≤ C * X ^ ε * A

theorem RatioBound.signed {ε : ℝ} (hu : RatioBound ε) : SignedBound ε := by
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨6 * C, by positivity, ?_⟩
  intro X A hX hA s hs
  have hb := h X A hX hA (s.image unsigned) (by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    obtain ⟨ha, hb, hc⟩ := hs i hi
    rw [unsigned_height ha.1, unsigned_rad]
    exact ⟨unsigned_ok ha, hb, hc⟩)
  have hc : (#s : ℝ) ≤ 6 * (#(s.image unsigned) : ℝ) := by
    exact_mod_cast signed_card s (fun i hi => (hs i hi).1.1)
  exact hc.trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring))

theorem signed_count (ε : ℝ) (he : 0 < ε) : SignedBound ε :=
  (ratio_count he).signed

def Restricted (a : ℝ) (x : ℤ) : Prop :=
  (ABC.radical x.natAbs : ℝ) ≤ (x.natAbs : ℝ) ^ a

/-- Ordered signed primitive triples in Kane's individual-radical formulation of Mazur's problem. -/
def mazur (a b c X : ℝ) : Set Signed :=
  {u | Primitive u ∧ (peak u : ℝ) ≤ X ∧
    Restricted a u.1 ∧ Restricted b u.2.1 ∧ Restricted c u.2.2}

lemma peak_le {u : Signed} {X : ℝ} :
    (peak u : ℝ) ≤ X ↔
      (u.1.natAbs : ℝ) ≤ X ∧ (u.2.1.natAbs : ℝ) ≤ X ∧ (u.2.2.natAbs : ℝ) ≤ X := by
  simp only [peak, Nat.cast_max, max_le_iff]

lemma signed_finite {s : Set Signed} {X : ℝ} (h : ∀ u ∈ s, (peak u : ℝ) ≤ X) :
    s.Finite := by
  let N := (⌈X⌉₊ : ℤ)
  have hi := Set.finite_Icc (-N) N
  refine (hi.prod (hi.prod hi)).subset ?_
  intro u hu
  have hn : peak u ≤ ⌈X⌉₊ := Nat.cast_le.mp ((h u hu).trans (Nat.le_ceil _))
  simp only [peak, max_le_iff] at hn
  change _ ∈ Set.Icc _ _ ∧ _ ∈ Set.Icc _ _ ∧ _ ∈ Set.Icc _ _
  simp only [Set.mem_Icc, N]
  omega

theorem mazur_finite (a b c X : ℝ) : (mazur a b c X).Finite :=
  signed_finite (X := X) fun _ h => h.2.1

lemma radical_submul (m n : ℕ) :
    ABC.radical (m * n) ≤ ABC.radical m * ABC.radical n := by
  simp only [ABC.radical_eq]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
    UniqueFactorizationMonoid.radical_mul_dvd

lemma productRad_le (u : Signed) : (productRad u : ℝ) ≤
    (ABC.radical u.1.natAbs : ℝ) * ABC.radical u.2.1.natAbs * ABC.radical u.2.2.natAbs := by
  unfold productRad
  exact_mod_cast (radical_submul _ _).trans (Nat.mul_le_mul_right _ (radical_submul _ _))

lemma mazur_rad {a b c X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {u : Signed} (hu : u ∈ mazur a b c X) :
    (productRad u : ℝ) ≤ (peak u : ℝ) ^ (a + b + c) := by
  obtain ⟨hp, _, ha', hb', hc'⟩ := hu
  have hh : 0 < (peak u : ℝ) := Nat.cast_pos.mpr (peak_pos hp.1)
  obtain ⟨h₁, h₂, h₃⟩ := peak_le.mp (le_refl (peak u : ℝ))
  rw [rpow_add hh, rpow_add hh]
  apply (productRad_le _).trans
  exact mul_le_mul (mul_le_mul
    (ha'.trans (rpow_le_rpow (by positivity) h₁ ha))
    (hb'.trans (rpow_le_rpow (by positivity) h₂ hb))
    (by positivity) (by positivity))
    (hc'.trans (rpow_le_rpow (by positivity) h₃ hc)) (by positivity) (by positivity)

lemma ratio_of_power {a X h r : ℝ} (ha : 1 ≤ a) (hh : 0 < h) (hhX : h ≤ X)
    (hr : r ≤ h ^ a) : r ≤ X ^ (a - 1) * h := by
  apply hr.trans
  rw [show h ^ a = h ^ (a - 1) * h by rw [← rpow_add_one hh.ne', sub_add_cancel]]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hh.le hhX (sub_nonneg.mpr ha)) hh.le

theorem SignedBound.mazur_upper {ε : ℝ} (hu : SignedBound ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b c X : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      1 ≤ a + b + c → 1 ≤ X →
      ((mazur a b c X).ncard : ℝ) ≤ C * X ^ (a + b + c - 1 + ε) := by
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨C, hC, ?_⟩
  intro a b c X ha hb hc habc hX
  have hX' := zero_lt_one.trans_le hX
  have hf := mazur_finite a b c X
  rw [Set.ncard_eq_toFinset_card _ hf, rpow_add hX', mul_comm (X ^ _), ← mul_assoc]
  refine h X _ hX (by positivity) _ ?_
  intro u hu
  have ht := hf.mem_toFinset.mp hu
  exact ⟨ht.1, ht.2.1, ratio_of_power habc (Nat.cast_pos.mpr (peak_pos ht.1.1))
    ht.2.1 (mazur_rad ha hb hc ht)⟩

/-- Any constant factor in front of `X ^ r` is eventually absorbed into any larger power `X ^ s`. -/
lemma power_gap {r s : ℝ} (h : r < s) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, C * X ^ r < X ^ s := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop C)] with X hX he
  rw [show s = s - r + r by ring, rpow_add hX]
  exact mul_lt_mul_of_pos_right he (by positivity)

def hits (r : ℝ) : Set RawTriple :=
  {t | Admissible t ∧ (rad t : ℝ) < (t.2.2 : ℝ) ^ r}

def box (r X : ℝ) : Set RawTriple := {t | t ∈ hits r ∧ (t.2.2 : ℝ) ≤ X}

lemma box_finite (r X : ℝ) : (box r X).Finite := by
  let N := ⌈X⌉₊
  apply (Set.finite_Iic (N, N, N)).subset
  rintro ⟨a, b, c⟩ ⟨⟨ht, _⟩, hX⟩
  have hc : c ≤ N := Nat.cast_le (α := ℝ) |>.mp (hX.trans (Nat.le_ceil X))
  have he : a + b = c := ht.2.2.1
  exact ⟨show a ≤ N by omega, show b ≤ N by omega, hc⟩

lemma height_gt_one {t : RawTriple} (ht : Admissible t) : 1 < (t.2.2 : ℝ) := by
  obtain ⟨ha, hb, hc, _⟩ := ht
  exact_mod_cast (show 1 < t.2.2 by omega)

lemma cube {t : RawTriple} (ht : Admissible t) : (rad t : ℝ) < (t.2.2 : ℝ) ^ (3 : ℝ) := by
  obtain ⟨ha, hb, hs, _⟩ := ht
  have hc : 0 < t.2.2 := by omega
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h : rad t ≤ t.1 * t.2.1 * t.2.2 := by
    rw [rad, ABC.radical_eq]
    exact Nat.radical_le_self_iff.mpr (by positivity)
  have h' : t.1 * t.2.1 * t.2.2 < t.2.2 ^ 3 := by
    rw [pow_succ, sq]
    have h₁ : t.1 < t.2.2 := by omega
    have h₂ : t.2.1 < t.2.2 := by omega
    gcongr
  exact_mod_cast h.trans_lt h'

/-- Uniform upper bound across the full range `1 ≤ r` of product-radical exponents. -/
theorem RatioBound.box_upper {ε : ℝ} (hb : RatioBound ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r X : ℝ}, 1 ≤ r → 1 ≤ X →
      ((box r X).ncard : ℝ) ≤ C * X ^ (min r 3 - 1 + ε) := by
  obtain ⟨C, hC, h⟩ := hb
  refine ⟨C, hC, ?_⟩
  intro r X hr hX
  have hp := zero_lt_one.trans_le hX
  have hf := box_finite r X
  rw [Set.ncard_eq_toFinset_card _ hf, rpow_add hp, mul_comm (X ^ _), ← mul_assoc]
  refine h X _ hX (by positivity) _ ?_
  intro t ht
  obtain ⟨⟨ha, hb⟩, hc⟩ := hf.mem_toFinset.mp ht
  refine ⟨ha, hc, ratio_of_power (le_min hr (by norm_num))
    (Nat.cast_pos.mpr (sum_pos ha)) hc ?_⟩
  rcases min_choice r 3 with he | he
  · rw [he]; exact hb.le
  · rw [he]; exact (cube ha).le

lemma count_image {a b c X r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : a + b + c < r) : (mazur a b c X).ncard ≤ 6 * (box r X).ncard := by
  have hf := mazur_finite a b c X
  have hg := box_finite r X
  rw [Set.ncard_eq_toFinset_card _ hf, Set.ncard_eq_toFinset_card _ hg]
  apply (signed_card _ fun i hi => (hf.mem_toFinset.mp hi).1.1).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
  have hm := hf.mem_toFinset.mp hu
  have ht := unsigned_ok hm.1
  apply hg.mem_toFinset.mpr
  refine ⟨⟨ht, ?_⟩, ?_⟩
  · apply lt_of_le_of_lt _ (rpow_lt_rpow_of_exponent_lt (height_gt_one ht) hr)
    rw [unsigned_height hm.1.1, unsigned_rad]
    exact mazur_rad ha hb hc hm
  · rw [unsigned_height hm.1.1]
    exact hm.2.1

/-- Asymptotic upper bound for the strict product-radical condition `rad(a b c) < c ^ r`. -/
theorem power_upper {r ε : ℝ} (hr : 1 ≤ r) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ((box r X).ncard : ℝ) < X ^ (min r 3 - 1 + ε) := by
  obtain ⟨C, _, h⟩ := (ratio_count (half_pos he)).box_upper
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    power_gap (show min r 3 - 1 + ε / 2 < min r 3 - 1 + ε by linarith) C] with X hX hu
  exact (h hr hX).trans_lt hu

def common (u : Signed) := Nat.gcd u.1.natAbs u.2.1.natAbs

def reduce (g : ℕ) (u : Signed) : Signed := (u.1 / g, u.2.1 / g, u.2.2 / g)

def dilate (g : ℕ) (u : Signed) : Signed := (g * u.1, g * u.2.1, g * u.2.2)

lemma common_pos {u : Signed} (h : Solution u) : 0 < common u :=
  Nat.gcd_pos_of_pos_left _ (magnitude_pos h).1

lemma recover {u : Signed} (h : Solution u) :
    dilate (common u) (reduce (common u) u) = u := by
  have ha : (common u : ℤ) ∣ u.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hb : (common u : ℤ) ∣ u.2.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hc : (common u : ℤ) ∣ u.2.2 := by
    rw [eq_neg_of_add_eq_zero_right h.1]
    exact dvd_neg.mpr (dvd_add ha hb)
  exact Prod.ext (Int.mul_ediv_cancel' ha)
    (Prod.ext (Int.mul_ediv_cancel' hb) (Int.mul_ediv_cancel' hc))

lemma scaled_primitive {v : Signed} {g : ℕ} (hg : 0 < g) (hs : Solution (dilate g v))
    (he : common (dilate g v) = g) : Primitive v := by
  have hn : (g : ℤ) ≠ 0 := by positivity
  simp only [Solution, dilate, ← mul_add, mul_eq_zero, hn, false_or, ne_eq] at hs
  refine ⟨hs, ?_⟩
  simp only [common, dilate, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left] at he
  exact Nat.eq_of_mul_eq_mul_left hg (he.trans (mul_one _).symm)

lemma primitive_reduce {u : Signed} (h : Solution u) : Primitive (reduce (common u) u) :=
  scaled_primitive (common_pos h) (by rwa [recover h]) (by rw [recover h])

lemma peak_dilate (g : ℕ) (u : Signed) : peak (dilate g u) = g * peak u := by
  simp only [peak, dilate, Int.natAbs_mul, Int.natAbs_natCast,
    mul_max_of_nonneg _ _ (Nat.zero_le g)]

/-- The radical of the primitive entry after dividing by `g` costs only `gcd(g, m)` of the modulus `m`. -/
lemma radical_after_division {g m x p : ℕ} (hg : 0 < g) (hx : 0 < x)
    (hm : m ∣ g * x) (hp : ABC.radical m ≤ p) :
    ABC.radical x * m ≤ p * Nat.gcd g m * x := by
  have hd : m ∣ Nat.gcd g m * x := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd hm (dvd_mul_right _ _)
  obtain ⟨k, hk⟩ := hd
  have hn := Nat.mul_pos (Nat.gcd_pos_of_pos_left m hg) hx
  have hs : ABC.radical x ≤ ABC.radical (Nat.gcd g m * x) := by
    simp only [ABC.radical_eq]
    exact Nat.le_of_dvd (Nat.radical_pos _)
      (UniqueFactorizationMonoid.radical_dvd_radical (dvd_mul_left _ _) hn.ne')
  rw [hk] at hs hn
  have hk' : k ≠ 0 := right_ne_zero_of_mul hn.ne'
  have ht : ABC.radical k ≤ k := by rw [ABC.radical_eq]; exact Nat.radical_le_self_iff.mpr hk'
  calc
    _ ≤ p * k * m := Nat.mul_le_mul_right _ (hs.trans
      ((radical_submul _ _).trans (Nat.mul_le_mul hp ht)))
    _ = _ := by rw [mul_assoc p (Nat.gcd g m), hk]; ring

end TruthMines.Core.NumberTheory.AbcCounting
