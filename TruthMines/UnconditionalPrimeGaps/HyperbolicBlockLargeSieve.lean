import TruthMines.UnconditionalPrimeGaps.BilinearLargeSieveAndVaughan

/-!
# Elementary Block-Separated Hyperbolic Bilinear Large Sieve

Proves an unconditional, contour-free (zero Perron integral) bound on hyperbolic bilinear
character sums `∑_{m ∈ I, n ∈ J, m * n ≤ X} a_m b_n χ(m * n)` averaged over primitive characters
with moduli `q ∈ [Q₁, Q₂]`:

By partitioning `I = (M₁, M₁ + M₂]` into `L ≥ 1` blocks of width `B = ⌈M₂ / L⌉`, the hyperbolic
region `{m * n ≤ X}` splits cleanly into `L` rectangular bilinear blocks (bounded by
`bilinear_multiplicative_large_sieve` + Cauchy–Schwarz over blocks) plus a thin boundary strip
(bounded by a single application of `multiplicative_large_sieve` + Cauchy–Schwarz over `(q, χ)`).
-/

set_option autoImplicit false

open scoped BigOperators
open DirichletCharacter Classical

namespace TruthMines.UnconditionalPrimeGaps

/-- Block width `B = ⌈M₂ / L⌉ = (M₂ + L - 1) / L`. -/
def blockWidth (M₂ L : ℕ) : ℕ := (M₂ + L - 1) / L

/-- Lower endpoint (exclusive) of block `j` inside `(M₁, M₁ + M₂]`. -/
def blockLo (M₁ M₂ L j : ℕ) : ℕ := min (M₁ + M₂) (M₁ + j * blockWidth M₂ L)

/-- Upper endpoint (inclusive) of block `j` inside `(M₁, M₁ + M₂]`. -/
def blockHi (M₁ M₂ L j : ℕ) : ℕ := min (M₁ + M₂) (M₁ + (j + 1) * blockWidth M₂ L)

/-- Interior `n`-cutoff `min(N₁ + N₂, X / blockHi)` for block `j`. -/
def blockNLim (M₁ M₂ N₁ N₂ X L j : ℕ) : ℕ :=
  if blockHi M₁ M₂ L j = 0 then N₁ else min (N₁ + N₂) (X / blockHi M₁ M₂ L j)

lemma blockLo_le_blockHi (M₁ M₂ L j : ℕ) : blockLo M₁ M₂ L j ≤ blockHi M₁ M₂ L j := by
  unfold blockLo blockHi
  exact min_le_min_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ j)) M₁)

lemma blockHi_sub_blockLo_le (M₁ M₂ L j : ℕ) :
    blockHi M₁ M₂ L j - blockLo M₁ M₂ L j ≤ blockWidth M₂ L := by
  unfold blockLo blockHi
  have h1 : (j + 1) * blockWidth M₂ L = j * blockWidth M₂ L + blockWidth M₂ L := by ring
  omega

lemma blockHi_last_eq (M₁ M₂ L : ℕ) (hL : 1 ≤ L) :
    blockHi M₁ M₂ L (L - 1) = M₁ + M₂ := by
  unfold blockHi blockWidth
  have hLpos : 0 < L := by omega
  have hmul : L * ((M₂ + L - 1) / L) ≥ M₂ := by
    have hdiv := Nat.div_add_mod (M₂ + L - 1) L
    have hmod : (M₂ + L - 1) % L < L := Nat.mod_lt _ hLpos
    omega
  have hsucc : L - 1 + 1 = L := by omega
  rw [hsucc]
  exact min_eq_left (by omega)

/-- Exact partition of `Finset.Icc (M₁ + 1) (M₁ + M₂)` into `L` consecutive blocks. -/
lemma sum_Icc_eq_sum_blocks {α : Type*} [AddCommMonoid α]
    (M₁ M₂ L : ℕ) (hL : 1 ≤ L) (f : ℕ → α) :
    (∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂), f m) =
      ∑ j ∈ Finset.range L,
        ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), f m := by
  have hrec : ∀ t : ℕ, t ≤ L →
      (∑ j ∈ Finset.range t,
        ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), f m) =
      ∑ m ∈ Finset.Icc (M₁ + 1) (blockLo M₁ M₂ L t), f m := by
    intro t ht
    induction t with
    | zero =>
        simp [blockLo]
    | succ t ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hlo_eq : blockLo M₁ M₂ L (t + 1) = blockHi M₁ M₂ L t := rfl
        rw [hlo_eq]
        have hM1_le : M₁ ≤ blockLo M₁ M₂ L t := by unfold blockLo; omega
        have hle : blockLo M₁ M₂ L t ≤ blockHi M₁ M₂ L t := blockLo_le_blockHi M₁ M₂ L t
        have hdisj : Disjoint (Finset.Icc (M₁ + 1) (blockLo M₁ M₂ L t))
            (Finset.Icc (blockLo M₁ M₂ L t + 1) (blockHi M₁ M₂ L t)) := by
          rw [Finset.disjoint_left]
          intro m hm1 hm2
          rw [Finset.mem_Icc] at hm1 hm2
          omega
        rw [← Finset.sum_union hdisj]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext m
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
  have hfinal := hrec L le_rfl
  have htop : blockLo M₁ M₂ L L = M₁ + M₂ := by
    have h := blockHi_last_eq M₁ M₂ L hL
    have hL1 : L - 1 + 1 = L := by omega
    unfold blockLo blockHi at *
    rwa [hL1] at h
  rw [htop] at hfinal
  exact hfinal.symm

/-- Boundary strip coefficient at integer `k` for the `L`-block hyperbolic split. -/
def stripCoeff (M₁ M₂ N₁ N₂ X L : ℕ) (a b : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range L,
    ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
      ∑ n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
          (fun n => blockNLim M₁ M₂ N₁ N₂ X L j < n ∧ m * n = k),
        a m * b n

/-- Exact algebraic decomposition of a hyperbolic bilinear character sum into `L` rectangular
blocks plus a single boundary-strip character sum over `k ∈ [1, X]`. -/
lemma hyperbolic_sum_eq_blocks_add_strip (M₁ M₂ N₁ N₂ X L q : ℕ) (hL : 1 ≤ L)
    (a b : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    (∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂),
      ∑ n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter (fun n => m * n ≤ X),
        a m * b n * χ ((m * n : ℕ) : ZMod q)) =
    (∑ j ∈ Finset.range L,
      ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
        ∑ n ∈ Finset.Icc (N₁ + 1) (blockNLim M₁ M₂ N₁ N₂ X L j),
          a m * b n * χ ((m * n : ℕ) : ZMod q)) +
    ∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q) := by
  rw [sum_Icc_eq_sum_blocks M₁ M₂ L hL]
  have hstrip : (∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)) =
      ∑ j ∈ Finset.range L,
        ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
          ∑ n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
              (fun n => m * n ≤ X ∧ blockNLim M₁ M₂ N₁ N₂ X L j < n),
            a m * b n * χ ((m * n : ℕ) : ZMod q) := by
    unfold stripCoeff
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_pos : 1 ≤ m := by rw [Finset.mem_Icc] at hm; omega
    have hinner : (∑ k ∈ Finset.Icc 1 X,
        ∑ n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
            (fun n => blockNLim M₁ M₂ N₁ N₂ X L j < n ∧ m * n = k),
          a m * b n * χ (k : ZMod q)) =
        ∑ k ∈ Finset.Icc 1 X,
          ∑ n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
              (fun n => m * n ≤ X ∧ blockNLim M₁ M₂ N₁ N₂ X L j < n),
            if m * n = k then a m * b n * χ ((m * n : ℕ) : ZMod q) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_filter]
      have hfeq : ((Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
            (fun n => m * n ≤ X ∧ blockNLim M₁ M₂ N₁ N₂ X L j < n)).filter (fun n => m * n = k) =
          (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter
            (fun n => blockNLim M₁ M₂ N₁ N₂ X L j < n ∧ m * n = k) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        constructor
        · rintro ⟨⟨hn, _, hgt⟩, heq⟩; exact ⟨hn, hgt, heq⟩
        · rintro ⟨hn, hgt, heq⟩; exact ⟨⟨hn, by omega, hgt⟩, heq⟩
      rw [hfeq]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.mp hn).2.2]
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hmn_mem : m * n ∈ Finset.Icc 1 X := by
      rw [Finset.mem_Icc]
      have hn1 : 1 ≤ n := by omega
      exact ⟨by nlinarith, hn.2.1⟩
    rw [Finset.sum_ite_eq (Finset.Icc 1 X) (m * n)]
    simp [hmn_mem]
  rw [hstrip, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  have hpart := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc (N₁ + 1) (N₁ + N₂)).filter (fun n => m * n ≤ X))
    (fun n => n ≤ blockNLim M₁ M₂ N₁ N₂ X L j)
    (fun n => a m * b n * χ ((m * n : ℕ) : ZMod q))
  rw [← hpart]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hn1, hn2⟩, _⟩, hle⟩; exact ⟨hn1, hle⟩
    · rintro ⟨hn1, hle⟩
      have hhi_pos : 0 < blockHi M₁ M₂ L j := by omega
      have hlim_eq : blockNLim M₁ M₂ N₁ N₂ X L j = min (N₁ + N₂) (X / blockHi M₁ M₂ L j) := by
        unfold blockNLim; simp [hhi_pos.ne']
      rw [hlim_eq] at hle
      have hn_le_N : n ≤ N₁ + N₂ := hle.trans (min_le_left _ _)
      have hn_le_div : n ≤ X / blockHi M₁ M₂ L j := hle.trans (min_le_right _ _)
      have hmn_le : m * n ≤ X := by
        calc m * n ≤ blockHi M₁ M₂ L j * n := Nat.mul_le_mul_right n hm.2
          _ ≤ blockHi M₁ M₂ L j * (X / blockHi M₁ M₂ L j) := Nat.mul_le_mul_left _ hn_le_div
          _ ≤ X := Nat.mul_div_le X (blockHi M₁ M₂ L j)
      exact ⟨⟨⟨hn1, hn_le_N⟩, hmn_le⟩, by rwa [hlim_eq]⟩
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, not_le]
    tauto

/-- **Unconditional Contour-Free Hyperbolic Bilinear Large Sieve Inequality**:
for any `1 ≤ Q₁ ≤ Q₂`, `L ≥ 1`, `M₁, M₂, N₁, N₂, X : ℕ`, and `a, b : ℕ → ℂ`,
`∑_{q=Q₁}^{Q₂} (1 / φ(q)) * ∑*_{χ mod q} ‖∑_{m ∈ (M₁, M₁+M₂], n ∈ (N₁, N₁+N₂], m*n ≤ X} a_m b_n χ(mn)‖`
is bounded by the `L`-block rectangular bilinear large sieve term plus the boundary-strip large sieve term. -/
theorem hyperbolic_bilinear_large_sieve (Q₁ Q₂ M₁ M₂ N₁ N₂ X L : ℕ)
    (hQ₁ : 1 ≤ Q₁) (hQ₁₂ : Q₁ ≤ Q₂) (hL : 1 ≤ L) (a b : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂),
          ∑ n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter (fun n => m * n ≤ X),
            a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) ≤
    (Real.sqrt (L : ℝ) / (Q₁ : ℝ)) *
      Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
        ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂), ‖a m‖ ^ 2) *
      Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) *
        ∑ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂), ‖b n‖ ^ 2) +
    Real.sqrt (∑ q ∈ Finset.Icc Q₁ Q₂, (1 : ℝ) / (q : ℝ)) *
      Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (X : ℝ)) *
        ∑ k ∈ Finset.Icc 1 X, ‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2) := by
  -- Step 1: Triangle inequality splitting interior L blocks from boundary strip.
  have htri : (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂),
          ∑ n ∈ (Finset.Icc (N₁ + 1) (N₁ + N₂)).filter (fun n => m * n ≤ X),
            a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) ≤
      (∑ j ∈ Finset.range L, ∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
            ∑ n ∈ Finset.Icc (N₁ + 1) (blockNLim M₁ M₂ N₁ N₂ X L j),
              a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) +
      (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)‖)) := by
    rw [Finset.sum_comm (s := Finset.range L) (t := Finset.Icc Q₁ Q₂), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_comm (s := Finset.range L), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [hyperbolic_sum_eq_blocks_add_strip M₁ M₂ N₁ N₂ X L q hL a b χ]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
  -- Step 2: Bound the interior L blocks via bilinear_multiplicative_large_sieve + CS over j.
  have hQ₁_pos : (0 : ℝ) < Q₁ := by exact_mod_cast (by omega : 0 < Q₁)
  have hblock : ∀ j ∈ Finset.range L,
      (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
            ∑ n ∈ Finset.Icc (N₁ + 1) (blockNLim M₁ M₂ N₁ N₂ X L j),
              a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) ≤
      (1 / (Q₁ : ℝ)) *
        Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
          ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), ‖a m‖ ^ 2) *
        Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) *
          ∑ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂), ‖b n‖ ^ 2) := by
    intro j _
    have hq_le : (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
            ∑ n ∈ Finset.Icc (N₁ + 1) (blockNLim M₁ M₂ N₁ N₂ X L j),
              a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) ≤
        (1 / (Q₁ : ℝ)) * (∑ q ∈ Finset.Icc Q₁ Q₂, ((q : ℝ) / (Nat.totient q : ℝ)) *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
              ∑ n ∈ Finset.Icc (N₁ + 1) (blockNLim M₁ M₂ N₁ N₂ X L j),
                a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have hq1 : (Q₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hphi_nn : (0 : ℝ) ≤ (Nat.totient q : ℝ) := Nat.cast_nonneg _
      have : 1 / (Nat.totient q : ℝ) = (1 / (q : ℝ)) * ((q : ℝ) / (Nat.totient q : ℝ)) := by
        have hqpos : (q : ℝ) ≠ 0 := by linarith
        field_simp [hqpos]
      rw [this]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hQ₁_pos hq1) (by positivity)
    let L₁ : ℕ := blockHi M₁ M₂ L j - blockLo M₁ M₂ L j
    let L₂ : ℕ := blockNLim M₁ M₂ N₁ N₂ X L j - N₁
    have hhi_eq : blockLo M₁ M₂ L j + L₁ = blockHi M₁ M₂ L j :=
      Nat.add_sub_cancel' (blockLo_le_blockHi M₁ M₂ L j)
    have hlim_eq : N₁ + L₂ = max N₁ (blockNLim M₁ M₂ N₁ N₂ X L j) := by dsimp [L₂]; omega
    have hIcc_N : Finset.Icc (N₁ + 1) (blockNLim M₁ M₂ N₁ N₂ X L j) =
        Finset.Icc (N₁ + 1) (N₁ + L₂) := by
      ext n; simp only [Finset.mem_Icc]; dsimp [L₂]; omega
    have hbil := bilinear_multiplicative_large_sieve Q₁ Q₂ (blockLo M₁ M₂ L j) L₁ N₁ L₂ hQ₁ hQ₁₂ a b
    rw [hhi_eq, ← hIcc_N] at hbil
    have hL₁_le : (L₁ : ℝ) ≤ (blockWidth M₂ L : ℝ) := by
      exact_mod_cast blockHi_sub_blockLo_le M₁ M₂ L j
    have hL₂_le : (L₂ : ℝ) ≤ (N₂ : ℝ) := by
      have : L₂ ≤ N₂ := by
        dsimp [L₂]; unfold blockNLim
        split_ifs
        · omega
        · have := min_le_left (N₁ + N₂) (X / blockHi M₁ M₂ L j); omega
      exact_mod_cast this
    have hN_sub : (∑ n ∈ Finset.Icc (N₁ + 1) (blockNLim M₁ M₂ N₁ N₂ X L j), ‖b n‖ ^ 2) ≤
        ∑ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂), ‖b n‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      refine ⟨hn.1, hn.2.trans ?_⟩
      unfold blockNLim
      split_ifs
      · omega
      · exact min_le_left _ _
    have hfac1 : ((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (L₁ : ℝ)) *
        (∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), ‖a m‖ ^ 2) ≤
        ((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
        (∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), ‖a m‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hfac2 : ((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (L₂ : ℝ)) *
        (∑ n ∈ Finset.Icc (N₁ + 1) (blockNLim M₁ M₂ N₁ N₂ X L j), ‖b n‖ ^ 2) ≤
        ((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) *
        (∑ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂), ‖b n‖ ^ 2) :=
      mul_le_mul (by nlinarith [Real.pi_pos]) hN_sub (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
    have hbil2 := hbil.trans (mul_le_mul (Real.sqrt_le_sqrt hfac1) (Real.sqrt_le_sqrt hfac2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc _ ≤ (1 / (Q₁ : ℝ)) * _ := hq_le
      _ ≤ (1 / (Q₁ : ℝ)) * _ := mul_le_mul_of_nonneg_left hbil2 (by positivity)
      _ = _ := by ring
  have hinterior : (∑ j ∈ Finset.range L, ∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j),
            ∑ n ∈ Finset.Icc (N₁ + 1) (blockNLim M₁ M₂ N₁ N₂ X L j),
              a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) ≤
      (Real.sqrt (L : ℝ) / (Q₁ : ℝ)) *
        Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
          ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂), ‖a m‖ ^ 2) *
        Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) *
          ∑ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂), ‖b n‖ ^ 2) := by
    have hsum1 := Finset.sum_le_sum hblock
    have hcs_j := weighted_cauchy_schwarz (Finset.range L)
      (w := fun _ => (1 : ℝ)) (x := fun _ => (1 : ℝ))
      (y := fun j => Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
        ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), ‖a m‖ ^ 2))
      (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (fun _ _ => Real.sqrt_nonneg _)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs_j
    have hsq_sum : (∑ j ∈ Finset.range L,
        (Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
          ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), ‖a m‖ ^ 2)) ^ 2) =
        ((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
          ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂), ‖a m‖ ^ 2 := by
      have hrew : ∀ j ∈ Finset.range L,
          (Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
            ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), ‖a m‖ ^ 2)) ^ 2 =
          ((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
            ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), ‖a m‖ ^ 2 := fun j _ =>
        Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← sum_Icc_eq_sum_blocks M₁ M₂ L hL]
    rw [hsq_sum] at hcs_j
    have hpull : (∑ j ∈ Finset.range L,
        (1 / (Q₁ : ℝ)) *
          Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
            ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), ‖a m‖ ^ 2) *
          Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) *
            ∑ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂), ‖b n‖ ^ 2)) =
        (1 / (Q₁ : ℝ)) *
          (∑ j ∈ Finset.range L,
            Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
              ∑ m ∈ Finset.Icc (blockLo M₁ M₂ L j + 1) (blockHi M₁ M₂ L j), ‖a m‖ ^ 2)) *
          Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) *
            ∑ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂), ‖b n‖ ^ 2) := by
      symm
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpull] at hsum1
    have hstep := hsum1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcs_j (by positivity)) (Real.sqrt_nonneg _))
    linarith [show (1 / (Q₁ : ℝ)) *
          (Real.sqrt (L : ℝ) *
            Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
              ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂), ‖a m‖ ^ 2)) *
          Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) *
            ∑ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂), ‖b n‖ ^ 2) =
        (Real.sqrt (L : ℝ) / (Q₁ : ℝ)) *
          Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ L : ℝ)) *
            ∑ m ∈ Finset.Icc (M₁ + 1) (M₁ + M₂), ‖a m‖ ^ 2) *
          Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) *
            ∑ n ∈ Finset.Icc (N₁ + 1) (N₁ + N₂), ‖b n‖ ^ 2) by ring]
  -- Step 3: Bound the boundary strip via CS + multiplicative_large_sieve.
  have hstrip_bound : (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)‖)) ≤
      Real.sqrt (∑ q ∈ Finset.Icc Q₁ Q₂, (1 : ℝ) / (q : ℝ)) *
        Real.sqrt (((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (X : ℝ)) *
          ∑ k ∈ Finset.Icc 1 X, ‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2) := by
    have hinner_q : ∀ q ∈ Finset.Icc Q₁ Q₂,
        ((1 : ℝ) / (Nat.totient q : ℝ)) *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)‖) ≤
        Real.sqrt ((1 : ℝ) / (q : ℝ)) *
          Real.sqrt (((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)‖ ^ 2) := by
      intro q hq
      have hq_pos : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
      have hqR_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
      have hcs_χ := weighted_cauchy_schwarz
        (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive))
        (w := fun _ => (1 : ℝ)) (x := fun _ => (1 : ℝ))
        (y := fun χ => ‖∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)‖)
        (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (fun _ _ => norm_nonneg _)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs_χ
      have hcard_le : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℝ) ≤
          (Nat.totient q : ℝ) := by
        have hle : (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card ≤
            Fintype.card (DirichletCharacter ℂ q) := Finset.card_filter_le _ _
        have : NeZero q := ⟨hq_pos.ne'⟩
        have htot : Fintype.card (DirichletCharacter ℂ q) = Nat.totient q :=
          Nat.card_eq_fintype_card.symm.trans
            (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q)
        exact_mod_cast (hle.trans_eq htot)
      have h1 := mul_le_mul_of_nonneg_left hcs_χ (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient q : ℝ))
      have h2 : (1 / (Nat.totient q : ℝ)) *
          Real.sqrt ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℝ) ≤
          Real.sqrt ((1 : ℝ) / (Nat.totient q : ℝ)) := by
        calc (1 / (Nat.totient q : ℝ)) *
              Real.sqrt ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℝ)
            ≤ (1 / (Nat.totient q : ℝ)) * Real.sqrt (Nat.totient q : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard_le) (by positivity)
          _ = Real.sqrt ((1 : ℝ) / (Nat.totient q : ℝ)) := by
              rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
              have hsq : Real.sqrt (Nat.totient q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hphi_pos).ne'
              field_simp [hsq, hphi_pos.ne']
              rw [Real.sq_sqrt hphi_pos.le]
      have h3 : Real.sqrt ((1 : ℝ) / (Nat.totient q : ℝ)) *
          Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)‖ ^ 2) =
          Real.sqrt ((1 : ℝ) / (q : ℝ)) *
            Real.sqrt (((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                ‖∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)‖ ^ 2) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hqR_pos.ne', hphi_pos.ne']
      calc _ ≤ (1 / (Nat.totient q : ℝ)) * _ := h1
        _ ≤ Real.sqrt ((1 : ℝ) / (Nat.totient q : ℝ)) * _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
        _ = _ := h3
    have hcs_q := weighted_cauchy_schwarz (Finset.Icc Q₁ Q₂)
      (w := fun _ => (1 : ℝ))
      (x := fun q => Real.sqrt ((1 : ℝ) / (q : ℝ)))
      (y := fun q => Real.sqrt (((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)‖ ^ 2))
      (fun _ _ => zero_le_one) (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    simp only [one_mul] at hcs_q
    have hsq_x : (∑ q ∈ Finset.Icc Q₁ Q₂, (Real.sqrt ((1 : ℝ) / (q : ℝ))) ^ 2) =
        ∑ q ∈ Finset.Icc Q₁ Q₂, (1 : ℝ) / (q : ℝ) :=
      Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (by positivity)
    have hsq_y : (∑ q ∈ Finset.Icc Q₁ Q₂,
        (Real.sqrt (((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)‖ ^ 2)) ^ 2) ≤
        ((Q₂ : ℝ) ^ 2 + 2 * Real.pi * (X : ℝ)) *
          ∑ k ∈ Finset.Icc 1 X, ‖stripCoeff M₁ M₂ N₁ N₂ X L a b k‖ ^ 2 := by
      have hrew : ∀ q ∈ Finset.Icc Q₁ Q₂,
          (Real.sqrt (((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)‖ ^ 2)) ^ 2 =
          ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ k ∈ Finset.Icc 1 X, stripCoeff M₁ M₂ N₁ N₂ X L a b k * χ (k : ZMod q)‖ ^ 2 :=
        fun _ _ => Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      rw [Finset.sum_congr rfl hrew]
      have hsub : Finset.Icc Q₁ Q₂ ⊆ Finset.Icc 1 Q₂ := Finset.Icc_subset_Icc hQ₁ le_rfl
      have hls := multiplicative_large_sieve Q₂ 0 X (hQ₁.trans hQ₁₂) (stripCoeff M₁ M₂ N₁ N₂ X L a b)
      simp only [zero_add] at hls
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hls
    rw [hsq_x] at hcs_q
    exact (Finset.sum_le_sum hinner_q).trans
      (hcs_q.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_y) (Real.sqrt_nonneg _)))
  linarith

end TruthMines.UnconditionalPrimeGaps
