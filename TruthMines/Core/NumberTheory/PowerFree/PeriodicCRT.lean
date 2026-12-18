module

public import TruthMines.Core.NumberTheory.PowerFree.MomentBounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Periodic root counts, Chinese-remainder multiplicativity, and `N^(1/k)`-split discrepancy

Periodic residue prediction, Chinese-remainder root bijections, Dirichlet series transfer from
initial-sum bounds, and `m^σ`-weighted `m^k`-divisibility discrepancy bounds for univariate
integer polynomials, consumed by `PolynomialPowerFree`, `SquarefreeBoxes`, `UniformSquarefree`,
`IntegralTwists`, and `RationalTwists`:

* **Periodic root counts and zero-removed discrepancy**: `congruence`, `rawCount`, `rho`,
  `frequency`, `rho_eq_card`, `certifies`, `periodic`, `raw_sandwich`, `relative`, `raw_compare`,
  `raw_error`, `discrepancy`, and `small_error`.
* **Chinese-remainder multiplicativity and squarefree prime-set moduli**: `same_residue`,
  `rho_mul`, `frequency_mul`, `frequency_one`, `modulus`, `modulus_injective`, `modulus_coprime`,
  `modulus_insert`, `frequency_prod`, and `modulus_squarefree`.
* **Prefix averages, Dirichlet series transfer, and `N^(1/k)` discrepancy split**: `Prefix`,
  `prefix_of_weighted`, `summable_of_prefix`, `summable_residues`, `majorant`, `scaled_discrepancy`,
  `Distribution`, `distribution_of_weighted`, and `Distribution.unweighted`.
-/

@[expose] public noncomputable section

open Filter Polynomial Real Finset

namespace TruthMines.Core.NumberTheory.PowerFree

def congruence (F : ℤ[X]) (q n : ℕ) : ℝ := if q ∣ value F n then 1 else 0

def rawCount (F : ℤ[X]) (q N : ℕ) : ℝ := ∑ n ∈ range N, congruence F q n

/-- Number of roots in a complete system of residues, with ρ(0) = 0. -/
def rho (F : ℤ[X]) (q : ℕ) : ℝ := rawCount F q q

def frequency (F : ℤ[X]) (k m : ℕ) : ℝ := rho F (m^k) / (m : ℝ)^k

theorem rho_eq_card (F : ℤ[X]) (q : ℕ) :
    rho F q = #((range q).filter (fun n => q ∣ value F n)) := by
  simp [rho, rawCount, congruence]

lemma rho_nonneg (F : ℤ[X]) (q : ℕ) : 0 ≤ rho F q := by rw [rho_eq_card]; positivity

lemma certifies (F : ℤ[X]) (q n : ℕ) :
    q ∣ value F n ↔ (F.map (Int.castRingHom (ZMod q))).eval (n : ZMod q) = 0 := by
  have he := eval_map_apply (p := F) (Int.castRingHom (ZMod q)) (n : ℤ)
  simp only [Int.coe_castRingHom, Int.cast_natCast] at he
  rw [he, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]; rfl

lemma periodic (F : ℤ[X]) (q : ℕ) : Function.Periodic (congruence F q) q := by
  intro n
  simp only [congruence, certifies, Nat.cast_add, ZMod.natCast_self, add_zero]

lemma raw_mul (F : ℤ[X]) (q b : ℕ) : rawCount F q (b*q) = b * rho F q := by
  induction b with
  | zero => simp [rawCount]
  | succ b ih =>
    rw [Nat.succ_mul, rawCount, sum_range_add]
    have hi (n : ℕ) : congruence F q (b*q+n) = congruence F q n := by
      rw [add_comm]
      simpa using (periodic F q).nat_mul b n
    simp only [hi, Nat.cast_succ, add_mul, one_mul]
    exact congrArg (· + rho F q) ih

lemma raw_mono (F : ℤ[X]) (q : ℕ) : Monotone (rawCount F q) := by
  intro a b h
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  intro n _ _
  unfold congruence; split <;> norm_num

lemma raw_sandwich (F : ℤ[X]) (q N : ℕ) (hq : 0 < q) :
    ((N/q : ℕ) : ℝ) * rho F q ≤ rawCount F q N ∧
      rawCount F q N ≤ (((N/q : ℕ) : ℝ) + 1) * rho F q := by
  rw [← raw_mul, ← Nat.cast_succ, ← raw_mul]
  exact ⟨raw_mono _ _ (Nat.div_mul_le_self ..),
    raw_mono _ _ (by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add hq).le)⟩

lemma relative (F : ℤ[X]) {q N : ℕ} (hq : 0 < q) (hN : q ≤ N) :
    (N : ℝ) * rho F q ≤ 2 * q * rawCount F q N := by
  have hn : (N : ℝ) ≤ 2 * q * ((N/q : ℕ) : ℝ) := by
    have hh : N ≤ 2 * q * (N/q) := by
      have ht := Nat.div_mul_le_self N q
      have hh := Nat.lt_div_mul_add (a := N) hq
      have hg := Nat.le_mul_of_pos_left q (Nat.div_pos hN hq)
      nlinarith
    exact_mod_cast hh
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (rho_nonneg F q)
    _ = _ := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (raw_sandwich F q N hq).1 (by positivity)

lemma raw_compare {F : ℤ[X]} (hn : F ≠ 0) (k N m : ℕ) :
    actual F k N m ≤ rawCount F (m^k) N ∧
      rawCount F (m^k) N ≤ actual F k N m + F.natDegree := by
  have ht : rawCount F (m^k) N =
      actual F k N m + (#((range N).filter (fun n => value F n = 0)) : ℝ) := by
    rw [← sum_boole, rawCount, actual, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h : value F n = 0 <;> simp [hit, congruence, h]
  rw [ht]
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ _⟩
  apply Nat.cast_le.mpr
  apply count_roots hn
  intro i hi
  exact Int.natAbs_eq_zero.mp (mem_filter.mp hi).2

lemma raw_error (F : ℤ[X]) (k N : ℕ) {m : ℕ} (hm : 0 < m) :
    |rawCount F (m^k) N - N * frequency F k m| ≤ rho F (m^k) := by
  let q := m^k
  have hq : 0 < q := pow_pos hm _
  have hq' := Nat.cast_pos (α := ℝ) |>.mpr hq
  have hl : ((N/q : ℕ) : ℝ) ≤ N/(q : ℝ) := by
    rw [le_div_iff₀ hq']; exact_mod_cast Nat.div_mul_le_self N q
  have hu : N/(q : ℝ) ≤ ((N/q : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hq', add_mul, one_mul]; exact_mod_cast (Nat.lt_div_mul_add (a := N) hq).le
  have he : N * frequency F k m = N / (q : ℝ) * rho F q := by
    rw [frequency, show (q : ℝ) = (m : ℝ)^k by simp [q], div_mul_eq_mul_div, mul_div_assoc]
  rw [he]
  obtain ⟨ha,hb⟩ := raw_sandwich F q N hq
  change |rawCount F q N - N / (q : ℝ) * rho F q| ≤ rho F q
  exact abs_sub_le_iff.mpr ⟨by linarith [mul_le_mul_of_nonneg_right hl (rho_nonneg F q)],
    by linarith [mul_le_mul_of_nonneg_right hu (rho_nonneg F q)]⟩

def discrepancy (F : ℤ[X]) (k N m : ℕ) := |actual F k N m - N * frequency F k m|

lemma small_error {F : ℤ[X]} (hn : F ≠ 0) (k N : ℕ) {m : ℕ} (hm : 0 < m) :
    discrepancy F k N m ≤ rho F (m^k) + F.natDegree := by
  obtain ⟨ha,hb⟩ := raw_compare hn k N m
  obtain ⟨hc,hd⟩ := abs_sub_le_iff.mp (raw_error F k N hm)
  exact abs_sub_le_iff.mpr ⟨by linarith [(Nat.cast_nonneg (α := ℝ) F.natDegree)], by linarith⟩

lemma same_residue (F : ℤ[X]) {q a b : ℕ} (he : a ≡ b [MOD q]) :
    q ∣ value F a ↔ q ∣ value F b := by
  rw [certifies, certifies, (ZMod.natCast_eq_natCast_iff ..).mpr he]

theorem rho_mul (F : ℤ[X]) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v) :
    rho F (u*v) = rho F u * rho F v := by
  simp only [rho_eq_card, ← Nat.cast_mul, ← card_product]
  apply congrArg Nat.cast
  apply card_bij (fun i _ => (i % u, i % v))
  · intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hu),
      (same_residue F (Nat.mod_modEq i u)).mpr ((dvd_mul_right ..).trans h)⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hv),
        (same_residue F (Nat.mod_modEq i v)).mpr ((dvd_mul_left ..).trans h)⟩⟩
  · intro i hi j hj h
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj h)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hi0 := mem_range.mp hi
    have hj0 := mem_range.mp hj
    obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder hc i j).property
    refine ⟨(Nat.chineseRemainder hc i j).val, mem_filter.mpr
      ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hc i j hu.ne' hv.ne'),
        hc.mul_dvd_of_dvd_of_dvd ((same_residue F h₁).mpr hi')
          ((same_residue F h₂).mpr hj')⟩, ?_⟩
    exact Prod.ext (Eq.trans h₁ (Nat.mod_eq_of_lt hi0)) (Eq.trans h₂ (Nat.mod_eq_of_lt hj0))

lemma frequency_mul (F : ℤ[X]) (k : ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) :
    frequency F k (u*v) = frequency F k u * frequency F k v := by
  rw [frequency, mul_pow, rho_mul F (pow_pos hu _) (pow_pos hv _) (hc.pow k k),
    Nat.cast_mul, mul_pow, frequency, frequency, div_mul_div_comm]

lemma frequency_one (F : ℤ[X]) (k : ℕ) : frequency F k 1 = 1 := by
  simp [frequency, rho_eq_card]

/-- The squarefree product of a finite set of primes. -/
def modulus (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, p.val

lemma modulus_pos (s : Finset Nat.Primes) : 0 < modulus s :=
  prod_pos (fun p _ => p.property.pos)

lemma modulus_injective : Function.Injective modulus := by
  have inj : Function.Injective (fun p : Nat.Primes => p.val) := fun _ _ h => Subtype.ext h
  have he (s : Finset Nat.Primes) :
      (modulus s).primeFactors = s.image (fun p => p.val) := by
    rw [← Nat.primeFactors_prod (s := s.image (fun p => p.val)) (by
      intro p hp
      obtain ⟨q,_,rfl⟩ := mem_image.mp hp
      exact q.property), prod_image inj.injOn]; rfl
  intro s t h
  have hi := (he s).symm.trans ((congrArg Nat.primeFactors h).trans (he t))
  exact Finset.image_injective inj hi

lemma modulus_coprime {p : Nat.Primes} {s : Finset Nat.Primes} (hp : p ∉ s) :
    p.val.Coprime (modulus s) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact (Nat.coprime_primes p.property q.property).mpr (fun he => hp (Subtype.ext he ▸ hq))

lemma modulus_insert {p : Nat.Primes} {s : Finset Nat.Primes} (hp : p ∉ s) :
    modulus (insert p s) = p.val * modulus s := prod_insert hp

lemma frequency_prod (F : ℤ[X]) (k : ℕ) (s : Finset Nat.Primes) :
    frequency F k (modulus s) = ∏ p ∈ s, frequency F k p.val := by
  induction s using Finset.induction_on with
  | empty => simp [modulus, frequency_one]
  | @insert p s hp ih =>
    rw [modulus_insert hp, frequency_mul _ _ p.property.pos (modulus_pos _) (modulus_coprime hp),
      ih, prod_insert hp]

lemma modulus_squarefree (s : Finset Nat.Primes) : Squarefree (modulus s) := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hp ih =>
    rw [modulus_insert hp, Nat.squarefree_mul (modulus_coprime hp)]
    exact ⟨p.property.squarefree,ih⟩

def Prefix (a : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ s ⊆ Icc 1 M,
    ∑ m ∈ s, a m ≤ C * (M : ℝ) ^ (1+ε)

private lemma scaled_rho {F : ℤ[X]} (hn : F ≠ 0) {M m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ M)
    (l : ℕ) :
    (M : ℝ)^(l+1) * rho F (m^(l+1)) ≤
      2 * M * ((m : ℝ)^l * actual F (l+1) (M^(l+1)) m + (M : ℝ)^l * F.natDegree) := by
  have he := relative F (pow_pos hm (l+1)) (Nat.pow_le_pow_left hm' (l+1))
  have hh := raw_compare hn (l+1) (M^(l+1)) m
  rw [Nat.cast_pow, Nat.cast_pow] at he
  refine he.trans ((mul_le_mul_of_nonneg_left hh.2 (by positivity)).trans ?_)
  rw [pow_succ (m : ℝ)]
  calc
    _ = 2 * m * ((m : ℝ)^l * actual F (l+1) (M^(l+1)) m + (m : ℝ)^l * F.natDegree) := by ring
    _ ≤ _ := by
      have ha := actual_nonneg F (l+1) (M^(l+1)) m
      gcongr

lemma sum_degree {M : ℕ} (l d : ℕ) {s : Finset ℕ} (hs : s ⊆ Icc 1 M) :
    ∑ _m ∈ s, (M : ℝ)^l * d ≤ (M : ℝ)^(l+1) * d := by
  have hc : #s ≤ M := (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  rw [sum_const, nsmul_eq_mul, pow_succ', mul_assoc]
  gcongr

theorem prefix_of_weighted {F : ℤ[X]} (hn : F ≠ 0) (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ)
    {l : ℕ} (hl : 1 ≤ l) {ε : ℝ} (he : 0 < ε) : Prefix (fun m => rho F (m^(l+1))) ε := by
  let τ : ℝ := ε / ((l+1 : ℕ) : ℝ)
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨C,hC,h⟩ := hw τ ht
  refine ⟨2 * (C + F.natDegree), by positivity, ?_⟩
  intro M hM s hs
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm' := zero_lt_one.trans_le hm
  let U := (M : ℝ)^(l+1)
  have hu : 0 < U := by unfold U; positivity
  have hh := h (M^(l+1)) l (Nat.one_le_pow _ _ hM) hl s
  rw [Nat.cast_pow, rpow_add hu, rpow_one, ← rpow_natCast_mul hm'.le,
    show ((l+1 : ℕ) : ℝ) * τ = ε from mul_div_cancel₀ _ (by positivity)] at hh
  apply le_of_mul_le_mul_left _ hu
  rw [mul_sum]
  have hf := sum_le_sum (s := s) (fun m h => scaled_rho hn
    (mem_Icc.mp (hs h)).1 (mem_Icc.mp (hs h)).2 l)
  apply hf.trans
  rw [← mul_sum, sum_add_distrib]
  calc
    _ ≤ 2 * M * (C * (U * (M : ℝ)^ε) + U * F.natDegree) :=
      mul_le_mul_of_nonneg_left (add_le_add hh (sum_degree _ _ hs)) (by positivity)
    _ ≤ 2 * M * (C * (U * (M : ℝ)^ε) + U * F.natDegree * (M : ℝ)^ε) := by
      gcongr 2 * (M : ℝ) * (_ + ?_)
      exact le_mul_of_one_le_right (by positivity) (one_le_rpow hm he.le)
    _ = _ := by rw [rpow_add hm', rpow_one]; ring

private lemma spread (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) {r : ℝ} (hr : 0 < r)
    {m n : ℕ} (hm : m < n) :
    (2 : ℝ)^(-(r+1)) * (a m * (m : ℝ)^(-r)) ≤
      ∑ j ∈ Icc 1 (2*n), if 1 ≤ m ∧ m ≤ j then a m * (j : ℝ)^(-(r+1)) else 0 := by
  by_cases hm' : m = 0
  · simp [hm', zero_rpow (by linarith : -r ≠ 0)]
  have hp := Nat.pos_of_ne_zero hm'
  have ht := Nat.cast_pos (α := ℝ) |>.mpr hp
  have he : (2 : ℝ)^(-(r+1)) * (a m * (m : ℝ)^(-r)) =
      ∑ _j ∈ Ico m (2*m), a m * (2 * (m : ℝ))^(-(r+1)) := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*m-m=m by omega,
      mul_rpow (by norm_num) ht.le, show -r = -(r+1)+1 by ring, rpow_add_one ht.ne']
    ring
  rw [he, ← sum_filter]
  refine le_trans (b := ∑ j ∈ Ico m (2*m), a m * (j : ℝ)^(-(r+1))) ?_ ?_
  · apply sum_le_sum
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr (hp.trans_le hl)) (by exact_mod_cast hu.le) (by linarith)) (ha m)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨hl,hu⟩ := mem_Ico.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.trans_le hl, by omega⟩,hp,hl⟩
    · intro j _ _
      exact mul_nonneg (ha m) (by positivity)

theorem summable_of_prefix (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) {δ : ℝ} (hd : 0 < δ)
    (hu : Prefix a (δ/2)) :
    Summable fun m : ℕ => a m * (m : ℝ)^(-(1+δ)) := by
  obtain ⟨C,hC,h⟩ := hu
  let r := 1+δ
  have hr : 0 < r := by unfold r; positivity
  let b := (2 : ℝ)^(-(r+1))
  have hb : 0 < b := by unfold b; positivity
  have hs : Summable (fun j : ℕ => (j : ℝ)^(-(1+δ/2))) := summable_nat_rpow.mpr (by linarith)
  apply summable_of_sum_range_le (c := C * series (1+δ/2) / b)
    (fun m => mul_nonneg (ha m) (by positivity))
  intro n
  rw [le_div_iff₀ hb, mul_comm, mul_sum]
  apply (sum_le_sum (s := range n) (fun _ hm => spread a ha hr (mem_range.mp hm))).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (Icc 1 (2*n))
    (fun i _ => by positivity)) hC.le)
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← sum_filter, ← sum_mul]
  have hpos : (0 : ℝ) < j := Nat.cast_pos.mpr (mem_Icc.mp hj).1
  have ht := h j (mem_Icc.mp hj).1 ((range n).filter (fun m => 1 ≤ m ∧ m ≤ j))
    (fun _ hi => mem_Icc.mpr (mem_filter.mp hi).2)
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (j : ℝ)^(-(r+1)))).trans
  rw [mul_assoc, ← rpow_add hpos, show 1+δ/2 + -(r+1) = -(1+δ/2) by unfold r; ring]

theorem summable_residues {F : ℤ[X]} (hn : F ≠ 0) (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ)
    {l : ℕ} (hl : 1 ≤ l) {δ : ℝ} (hd : 0 < δ) :
    Summable fun m : ℕ => rho F (m^(l+1)) * (m : ℝ)^(-(1+δ)) :=
  summable_of_prefix _ (fun _ => rho_nonneg ..) hd
    (prefix_of_weighted hn hw hl (half_pos hd))

private lemma scale {l : ℕ} {a r d x σ δ : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hx : 0 < x) (hσ : 0 ≤ σ) (hδ : 0 < δ) (hl : σ+δ ≤ l)
    (h : |a - x^(l+1)*r| ≤ r+d) :
    x^(-σ) * |a - x^(l+1)*r| ≤ x^(1+δ) * (r+d) + x^(-(l:ℝ)) * a := by
  rcases le_total 1 x with h' | h'
  · refine (mul_le_mul (rpow_le_rpow_of_exponent_le h'
      (by linarith : -σ ≤ 1+δ)) h (abs_nonneg _) (by positivity)).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  have he : x^(-σ) * x^(l+1) ≤ x^(1+δ) := by
    rw [← rpow_natCast, ← rpow_add hx, Nat.cast_add, Nat.cast_one]
    exact rpow_le_rpow_of_exponent_ge hx h' (by linarith)
  have hh : |a - x^(l+1)*r| ≤ a + x^(l+1)*r := by
    have := mul_nonneg (pow_nonneg hx.le (l+1)) hr
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x^(-σ))).trans
  rw [mul_add, ← mul_assoc, add_comm]
  exact add_le_add (mul_le_mul he (le_add_of_nonneg_right hd) hr (by positivity))
    (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge hx h' (by linarith)) ha)

def majorant (F : ℤ[X]) (k : ℕ) (δ : ℝ) (m : ℕ) :=
  (rho F (m^k) + F.natDegree) * (m : ℝ)^(-(1+δ))

lemma majorant_nonneg (F : ℤ[X]) (k : ℕ) (δ : ℝ) (m : ℕ) : 0 ≤ majorant F k δ m :=
  mul_nonneg (add_nonneg (rho_nonneg ..) (Nat.cast_nonneg _)) (by positivity)

lemma majorant_summable {F : ℤ[X]} (hn : F ≠ 0) (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ)
    {l : ℕ} (hl : 1 ≤ l) {δ : ℝ} (hd : 0 < δ) : Summable (majorant F (l+1) δ) := by
  have hs : Summable (fun m : ℕ => (m : ℝ)^(-(1+δ))) := summable_nat_rpow.mpr (by linarith)
  unfold majorant
  simp only [add_mul]
  exact (summable_residues hn hw hl hd).add (hs.mul_left _)

lemma discrepancy_zero (F : ℤ[X]) (N l : ℕ) : discrepancy F (l+1) N 0 = 0 := by
  simp [discrepancy, frequency, actual, hit]

theorem scaled_discrepancy {F : ℤ[X]} (hn : F ≠ 0) {N l : ℕ} {B σ δ : ℝ}
    (hB : 0 < B) (hN : B^(l+1) = N) (hσ : 0 ≤ σ) (hδ : 0 < δ) (hl : σ+δ ≤ l)
    (m : ℕ) :
    (m : ℝ)^σ * discrepancy F (l+1) N m ≤
      B^(σ+(1+δ)) * majorant F (l+1) δ m +
        B^(σ-(l : ℝ)) * ((m : ℝ)^l * actual F (l+1) N m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [discrepancy_zero, mul_zero]
    exact add_nonneg (mul_nonneg (by positivity) (majorant_nonneg ..))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (actual_nonneg ..)))
  have hm' := Nat.cast_pos (α := ℝ) |>.mpr hm
  have hx : 0 < B / (m : ℝ) := by positivity
  have heq : (N : ℝ) * frequency F (l+1) m =
      (B / m)^(l+1) * rho F (m^(l+1)) := by
    rw [div_pow, hN, div_mul_eq_mul_div, mul_div_assoc, frequency]
  have hu := small_error hn (l+1) N hm
  rw [discrepancy, heq] at hu ⊢
  have he : (m : ℝ)^σ = B^σ * (B/m)^(-σ) := by
    rw [rpow_neg hx.le, div_rpow hB.le hm'.le]
    have := rpow_pos_of_pos hB σ
    field_simp
  rw [he, mul_assoc]
  apply (mul_le_mul_of_nonneg_left (scale (actual_nonneg ..) (rho_nonneg ..)
    (Nat.cast_nonneg _) hx hσ hδ hl hu) (by positivity : 0 ≤ B^σ)).trans_eq
  rw [mul_add, majorant, rpow_add hB, rpow_sub hB, rpow_neg hx.le, rpow_natCast,
    div_pow, div_rpow hB.le hm'.le, rpow_neg hm'.le, rpow_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

def Distribution (F : ℤ[X]) (k : ℕ) (σ ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    Summable (fun m : ℕ => (m : ℝ)^σ * discrepancy F k N m) ∧
    ∑' m : ℕ, (m : ℝ)^σ * discrepancy F k N m ≤ C * (N : ℝ)^((1+σ)/k+ε)

private lemma balance {N : ℕ} (hN : 1 ≤ N) {l : ℕ}
    {σ ε δ : ℝ} (hd : 0 < δ) (he : δ ≤ ε) :
    let B := (N : ℝ)^(((l+1 : ℕ) : ℝ)⁻¹)
    let T := (N : ℝ)^((1+σ)/((l+1 : ℕ) : ℝ)+ε)
    B^(σ+(1+δ)) ≤ T ∧ B^(σ-(l : ℝ)) * (N : ℝ)^(1+ε) = T := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hk : (1 : ℝ) ≤ ((l+1 : ℕ) : ℝ) := by norm_cast; omega
  dsimp only
  constructor
  · rw [← rpow_mul hn'.le]
    apply rpow_le_rpow_of_exponent_le hn
    rw [inv_mul_eq_div, show σ+(1+δ) = 1+σ+δ by ring, add_div]
    exact add_le_add le_rfl ((div_le_self hd.le hk).trans he)
  · rw [← rpow_mul hn'.le, ← rpow_add hn']
    congr 1
    push_cast
    field_simp
    ring

theorem distribution_of_weighted {F : ℤ[X]} (hn : F ≠ 0)
    (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ) {l : ℕ} (hl : 1 ≤ l)
    {σ ε : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < l) (he : 0 < ε) :
    Distribution F (l+1) σ ε := by
  let δ := min ((l : ℝ)-σ) ε
  have hd : 0 < δ := lt_min (sub_pos.mpr hσ') he
  have hδ : σ+δ ≤ l := by linarith [show δ ≤ (l : ℝ)-σ from min_le_left ..]
  have hs := majorant_summable hn hw hl hd
  let R := ∑' m, majorant F (l+1) δ m
  have hr : 0 ≤ R := tsum_nonneg (fun i => majorant_nonneg ..)
  obtain ⟨C,hC,h⟩ := hw ε he
  refine ⟨R+C, by positivity, ?_⟩
  intro N hN
  let B := (N : ℝ)^(((l+1 : ℕ) : ℝ)⁻¹)
  let T := (N : ℝ)^((1+σ)/((l+1 : ℕ) : ℝ)+ε)
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hb : 0 < B := by unfold B; positivity
  have hbn : B^(l+1) = N := rpow_inv_natCast_pow hn'.le (Nat.succ_ne_zero _)
  have heq : B^(σ+(1+δ)) ≤ T ∧ B^(σ-(l : ℝ)) * (N : ℝ)^(1+ε) = T :=
    balance hN hd (min_le_right ..)
  have hbnd (s : Finset ℕ) : ∑ m ∈ s, (m : ℝ)^σ * discrepancy F (l+1) N m ≤ (R+C)*T := by
    refine (sum_le_sum (fun m _ => scaled_discrepancy hn hb hbn hσ hd hδ m)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_mul]
    apply add_le_add
    · rw [mul_comm R]
      exact mul_le_mul heq.1 (hs.sum_le_tsum _ (fun _ _ => majorant_nonneg ..))
        (sum_nonneg (fun _ _ => majorant_nonneg ..)) (by unfold T; positivity)
    · apply (mul_le_mul_of_nonneg_left (h N l hN hl s)
        (by positivity : 0 ≤ B^(σ-(l : ℝ)))).trans_eq
      rw [mul_left_comm, heq.2]
  have hp : (0 : ℕ → ℝ) ≤ fun m : ℕ => (m : ℝ)^σ * discrepancy F (l+1) N m :=
    fun m => mul_nonneg (by positivity) (abs_nonneg _)
  exact ⟨summable_of_sum_le hp hbnd, Real.tsum_le_of_sum_le hp hbnd⟩

lemma Distribution.unweighted {F : ℤ[X]} {k : ℕ} {ε : ℝ} (h : Distribution F k 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      Summable (discrepancy F k N) ∧
      ∑' m : ℕ, discrepancy F k N m ≤ C * (N : ℝ)^(1/(k : ℝ)+ε) := by
  simpa [Distribution] using h

end TruthMines.Core.NumberTheory.PowerFree
