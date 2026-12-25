module

public import TruthMines.Results.NestedSymmetricModularCircuits.Defs
public import TruthMines.Results.NestedSymmetricModularCircuits.BinomialPeriod
public import TruthMines.Results.NestedSymmetricModularCircuits.PolynomialDegree
public import TruthMines.Results.NestedSymmetricModularCircuits.DepthTwoLower
public import TruthMines.Results.NestedSymmetricModularCircuits.NestedUpper

/-!
# Depth-2 vs. Depth-`2h` Separations for Nested Block-Symmetric Modular Circuits

Establishes unconditional **same-function** super-polynomial (subexponential-exponent) size
separations between depth `2` and depth `2h` (`h ≥ 2`) for `MOD_m`-circuits
(`r = m.primeFactors.card ≥ 2`) computing `boolAnd` and `boolOr` under nested wreath-product
symmetry `Aut(T_n^k) = Sym_{k₁} ≀ ⋯ ≀ Sym_{k_h}`.

This provides partial progress on **Open Question 1** of Benedikt Pago, *Optimal Lower Bounds for
Symmetric Modular Circuits*, ICALP 2026, LIPIcs Vol. 374, pp. 187:1–187:20 (`arXiv:2604.04760v2`,
Section 1.1, p. 3 & Section 6, p. 20), which asks whether nested block-symmetric `MOD_m`-circuits
exhibit a size-depth tradeoff—specifically motivated by the gap between Pago's depth-`2h`
construction of size `2^{Θ(n^{1/(h · r)} log n)}` (Corollary 1.3) and the depth-`(h + 1)`
construction (`h ≥ 2`, circuit depth `d = h + 1 ≥ 3`) of Idziak, Kawałek, and Krzaczkowski
(*LICS 2022*, Proposition 4.3, `arXiv:2106.02947`, p. 8) of size
`2^{O(n^{1 / ((r - 1)(h - 1) + (ϖ(m) - 1))} log n)}`, where `ϖ(m)` counts prime divisors of `m`
that are at least `r = ω(m)` (informally summarized by Pago, p. 3, via the simplified approximate
expression `2^{Θ(n^{1/(h · (r - 1))} log n)}`):

* **Tightness at depth `2` and scope relative to Pago's question:** Under full `Sym_n`-symmetry,
  depth-2 `MOD_m`-circuits already achieve the optimal constant-depth size
  `2^{Θ_m(n^{1/r} log n)}` (Idziak–Kawałek–Krzaczkowski, *LICS 2022*, Proposition 3.1; Pago,
  *ICALP 2026*, Theorem 1.1), so no size-depth tradeoff exists above depth `2`. Our depth-`2`
  gate lower bound `(k.choose (s + 1)) ^ ((s + 1) ^ (h - 1)) = 2^{Ω((n / m^h)^{1/r} log k)}` on
  balanced height-`h` trees (`n = k^h`, fixed `h ≥ 2`) matches this fully symmetric depth-`2`
  upper bound up to `h`-dependent factors in the exponent—showing that relaxing `Sym_n`-symmetry
  to nested `TreeAut`-symmetry gives no asymptotic improvement in the `n^{1/r}` exponent at depth
  `2`, whereas depth `2h` achieves `2^{O_{m,h}(n^{1/(h r)} log n)}`. Intermediate depths
  `3 ≤ d < 2h`—and in particular Pago's Section 6 question of whether depth `h + 1` (or any depth
  `< 2h`) can match the depth-`2h` optimal size—remain open.
* **Model fidelity (`ModCircuit.HasNoConstantSources`):** Every constructed upper-bound circuit
  satisfies `ModCircuit.HasNoConstantSources` (matching Pago §2.2, where every source node of the
  circuit DAG is a variable input gate), while every lower bound holds in the broader `ModCircuit`
  model (allowing arbitrary non-input gates with no incoming wires and requiring no circuit
  rigidity).
-/

@[expose] public section

namespace TruthMines.Results.NestedSymmetricModularCircuits

private theorem two_le_and_not_prime_of_two_le_primeFactors
    {m : ℕ} (hr : 2 ≤ m.primeFactors.card) : 2 ≤ m ∧ ¬ m.Prime := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp at hr
  refine ⟨hm2, fun hp => ?_⟩
  rw [hp.primeFactors, Finset.card_singleton] at hr
  omega

private theorem pow_le_choose :
    ∀ {B : ℕ} (_ : 1 ≤ B) (j : ℕ) {k : ℕ} (_ : B * j ≤ k), B ^ j ≤ k.choose j
  | _, _, 0, _, _ => by simp
  | B, hB, j + 1, k, hBk => by
    have hk1 : 1 ≤ k := by
      have : 1 ≤ B * (j + 1) := Nat.mul_pos hB (Nat.succ_pos j)
      omega
    have hBk' : B * j ≤ k - 1 := by
      have : B * (j + 1) = B * j + B := by ring
      omega
    have hih : B ^ j ≤ (k - 1).choose j := pow_le_choose hB j hBk'
    have habs : (j + 1) * k.choose (j + 1) = k * (k - 1).choose j := by
      have h1 := Nat.add_one_mul_choose_eq (k - 1) j
      rw [Nat.sub_add_cancel hk1] at h1
      linarith
    have hmul : (j + 1) * B ^ (j + 1) ≤ (j + 1) * k.choose (j + 1) := by
      calc
        (j + 1) * B ^ (j + 1) = (B * (j + 1)) * B ^ j := by ring
        _ ≤ k * B ^ j := Nat.mul_le_mul_right _ hBk
        _ ≤ k * (k - 1).choose j := Nat.mul_le_mul_left k hih
        _ = (j + 1) * k.choose (j + 1) := habs.symm
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)

private theorem mem_zip_replicate {α β : Type*} (n : ℕ) (a : α) (b : β) {p : α × β}
    (hp : p ∈ List.zip (List.replicate n a) (List.replicate n b)) : p = (a, b) := by
  induction n with
  | zero => simp at hp
  | succ n ih =>
    simp only [List.replicate_succ, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih hp

/-- Quantitative same-function size-depth tradeoff on balanced height-`h` trees
`T_{k^h}^{(k, …, k)}` (`h ≥ 2`, `r = m.primeFactors.card ≥ 2`, `k ≥ m * 2 ^ r`): there exists a
scale `s ≥ 2` with `m * s ^ r ≤ k < m * (s + 1) ^ r` such that for both `f = boolAnd` and
`f = boolOr`, depth-`2h` `TreeAut`-symmetric `MOD_m`-circuits without constant source gates
compute `f` in size `≤ h * k^h * (2 m k + 2)^((m + 2) m (s + 1) + 5)`, whereas every depth-`2`
`TreeAut`-symmetric `MOD_m`-circuit computing the same function `f` has at least
`(k.choose (s + 1)) ^ ((s + 1) ^ (h - 1))` gates. -/
theorem nested_symmetric_mod_size_depth_tradeoff_aux
    {m : ℕ} (hr : 2 ≤ m.primeFactors.card)
    {h : ℕ} (hh : 2 ≤ h)
    {k : ℕ} (hk : m * 2 ^ m.primeFactors.card ≤ k) :
    ∃ s : ℕ,
      2 ≤ s ∧
      m * s ^ m.primeFactors.card ≤ k ∧
      k < m * (s + 1) ^ m.primeFactors.card ∧
      ∀ f : (TreeLeaf (List.replicate h k) → Bool) → Bool,
        (f = boolAnd ∨ f = boolOr) →
        (∃ C_deep : ModCircuit (TreeLeaf (List.replicate h k)) m,
          C_deep.depth ≤ 2 * h ∧
          C_deep.IsSymmetric (TreeAut (List.replicate h k)) ∧
          C_deep.HasNoConstantSources ∧
          C_deep.Computes f ∧
          C_deep.size ≤ h * k ^ h * (2 * m * k + 2) ^ ((m + 2) * m * (s + 1) + 5)) ∧
        (∀ C_shallow : ModCircuit (TreeLeaf (List.replicate h k)) m,
          C_shallow.depth ≤ 2 →
          C_shallow.IsSymmetric (TreeAut (List.replicate h k)) →
          C_shallow.Computes f →
          (k.choose (s + 1)) ^ ((s + 1) ^ (h - 1)) ≤ C_shallow.numGates) := by
  obtain ⟨hm2, hnot_prime⟩ := two_le_and_not_prime_of_two_le_primeFactors hr
  set r := m.primeFactors.card
  let s := optBlockParam m r k
  obtain ⟨hs2, hms_le, hk_lt⟩ := optBlockParam_spec (by omega) (by omega) hk
  refine ⟨s, hs2, hms_le, hk_lt, ?_⟩
  intro f hf
  have hne : List.replicate h k ≠ [] := by
    intro h0
    have : (List.replicate h k).length = 0 := by simp [h0]
    simp at this
    omega
  have hk_ge1 : 1 ≤ k := by
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    nlinarith
  have hk_lt_Br : k < (m * (s + 1)) ^ r := by
    calc
      k < m * (s + 1) ^ r := hk_lt
      _ ≤ m ^ r * (s + 1) ^ r :=
        Nat.mul_le_mul_right _ (le_self_pow₀ (by omega) (by omega))
      _ = (m * (s + 1)) ^ r := (Nat.mul_pow m (s + 1) r).symm
  have hks_ub : ∀ k' ∈ List.replicate h k,
      1 ≤ k' ∧ k' ≤ k ∧ k' < (m * (s + 1)) ^ r := by
    intro k' hk'
    rw [List.eq_of_mem_replicate hk']
    exact ⟨hk_ge1, le_rfl, hk_lt_Br⟩
  have hB1 : 1 ≤ m * (s + 1) := Nat.mul_pos (by omega) (Nat.succ_pos s)
  have hper_s : binomialModPeriod m s ≤ k :=
    le_of_lt (lt_of_lt_of_le (binomialModPeriod_lt_mul_pow (by omega) hr hs2) hms_le)
  have h2s : 2 * (s + 1) ≤ k :=
    le_trans (two_mul_succ_le_binomialModPeriod hm2 hnot_prime s) hper_s
  constructor
  · rcases hf with rfl | rfl
    · obtain ⟨C, hd, hsym, hncs, hcomp, hsz⟩ :=
        depth_two_h_nested_symmetric_mod_upper hr (List.replicate h k) hne
          k (m * (s + 1)) hB1 hks_ub
      refine ⟨C, ?_, hsym, hncs, hcomp, ?_⟩
      · simpa using hd
      · simpa [List.length_replicate, List.prod_replicate, mul_assoc] using hsz
    · obtain ⟨C, hd, hsym, hncs, hcomp, hsz⟩ :=
        depth_two_h_nested_symmetric_mod_or_upper hr (List.replicate h k) hne
          k (m * (s + 1)) hB1 hks_ub
      refine ⟨C, ?_, hsym, hncs, hcomp, ?_⟩
      · simpa using hd
      · simpa [List.length_replicate, List.prod_replicate, mul_assoc] using hsz
  · intro C_shallow hdepth hsym hcomp
    rcases hf with rfl | rfl
    · obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, (Nat.sub_add_cancel (by omega : 1 ≤ h)).symm⟩
      simp only [Nat.add_sub_cancel]
      have hlen' : (List.replicate h' k).length = (List.replicate h' s).length := by simp
      have hper' : ∀ p ∈ List.zip (List.replicate h' k) (List.replicate h' s),
          binomialModPeriod m p.2 ≤ p.1 := by
        intro p hp
        rw [mem_zip_replicate h' k s hp]
        exact hper_s
      have hprod_s : ((List.replicate h' s).map (· + 1)).prod = (s + 1) ^ h' := by
        simp [List.map_replicate, List.prod_replicate]
      rw [← hprod_s]
      exact depth_two_nested_symmetric_mod_lower hm2 k s
        (List.replicate h' k) (List.replicate h' s) hlen' h2s hper_s hper'
        C_shallow hdepth hsym hcomp
    · obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, (Nat.sub_add_cancel (by omega : 1 ≤ h)).symm⟩
      simp only [Nat.add_sub_cancel]
      have hlen' : (List.replicate h' k).length = (List.replicate h' s).length := by simp
      have hper' : ∀ p ∈ List.zip (List.replicate h' k) (List.replicate h' s),
          binomialModPeriod m p.2 ≤ p.1 := by
        intro p hp
        rw [mem_zip_replicate h' k s hp]
        exact hper_s
      have hprod_s : ((List.replicate h' s).map (· + 1)).prod = (s + 1) ^ h' := by
        simp [List.map_replicate, List.prod_replicate]
      rw [← hprod_s]
      exact depth_two_nested_symmetric_mod_or_lower hm2 k s
        (List.replicate h' k) (List.replicate h' s) hlen' h2s hper_s hper'
        C_shallow hdepth hsym hcomp

/-- Super-polynomial same-function depth-`2` vs. depth-`2h` separation on balanced height-`h`
trees (partial progress on Pago, *ICALP 2026*, Open Question 1): for every composite modulus `m`
with `r = m.primeFactors.card ≥ 2`, every fixed nesting height `h ≥ 2`, and every polynomial
exponent `E : ℕ`, for all sufficiently large fanout `k`, and for both `f = boolAnd` and
`f = boolOr`, there exists a depth-`2h` `TreeAut (List.replicate h k)`-symmetric `MOD_m`-circuit
`C_deep` without constant source gates computing `f` such that every depth-`2`
`TreeAut (List.replicate h k)`-symmetric `MOD_m`-circuit `C_shallow` computing the same function
`f` satisfies `(C_deep.size) ^ E < C_shallow.numGates` and `(C_deep.size) ^ E < C_shallow.size`. -/
theorem nested_symmetric_mod_superpolynomial_depth_separation_aux
    {m : ℕ} (hr : 2 ≤ m.primeFactors.card)
    {h : ℕ} (hh : 2 ≤ h)
    (E : ℕ) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∀ f : (TreeLeaf (List.replicate h k) → Bool) → Bool,
        (f = boolAnd ∨ f = boolOr) →
        ∃ C_deep : ModCircuit (TreeLeaf (List.replicate h k)) m,
          C_deep.depth ≤ 2 * h ∧
          C_deep.IsSymmetric (TreeAut (List.replicate h k)) ∧
          C_deep.HasNoConstantSources ∧
          C_deep.Computes f ∧
          ∀ C_shallow : ModCircuit (TreeLeaf (List.replicate h k)) m,
            C_shallow.depth ≤ 2 →
            C_shallow.IsSymmetric (TreeAut (List.replicate h k)) →
            C_shallow.Computes f →
            C_deep.size ^ E < C_shallow.numGates ∧ C_deep.size ^ E < C_shallow.size := by
  obtain ⟨hm2, _⟩ := two_le_and_not_prime_of_two_le_primeFactors hr
  set r := m.primeFactors.card
  let A : ℕ := 1 + h * (2 * r + 1) + (2 * r + 2) * ((m + 2) * m + 5)
  let C₀ : ℕ := E * A
  let S₀ : ℕ := max (2 * m + h + 2) (C₀ + 1)
  refine ⟨m * S₀ ^ r, ?_⟩
  intro k hk f hf
  have hS₀_ge2 : 2 ≤ S₀ := le_trans (by omega : 2 ≤ 2 * m + h + 2) (le_max_left _ _)
  have hk_min : m * 2 ^ r ≤ k :=
    le_trans (Nat.mul_le_mul_left m (Nat.pow_le_pow_left hS₀_ge2 r)) hk
  obtain ⟨s, hs2, hms_le, hk_lt, htrade⟩ :=
    nested_symmetric_mod_size_depth_tradeoff_aux hr hh hk_min
  obtain ⟨⟨C_deep, hcd_depth, hcd_sym, hcd_ncs, hcd_comp, hcd_size⟩, hshallow⟩ :=
    htrade f hf
  refine ⟨C_deep, hcd_depth, hcd_sym, hcd_ncs, hcd_comp, ?_⟩
  intro C_shallow hcs_depth hcs_sym hcs_comp
  have hS₀_le_s : S₀ ≤ s := by
    by_contra hlt
    have hs1_le : s + 1 ≤ S₀ := by omega
    have hpow_le : m * (s + 1) ^ m.primeFactors.card ≤ m * S₀ ^ m.primeFactors.card :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_left hs1_le _)
    have hk' : m * S₀ ^ m.primeFactors.card ≤ k := hk
    omega
  have hlin_s : 2 * m + h + 2 ≤ s := le_trans (le_max_left _ _) hS₀_le_s
  have hC₀_lt : C₀ < s + 1 := by
    have : C₀ + 1 ≤ s := le_trans (le_max_right _ _) hS₀_le_s
    omega
  have hs1_le_sq : s + 1 ≤ s ^ 2 := by nlinarith
  have hk_ge1 : 1 ≤ k := by
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    nlinarith
  have hk_le_spow : k ≤ s ^ (2 * r + 1) := by
    calc
      k ≤ m * (s + 1) ^ r := le_of_lt hk_lt
      _ ≤ s * (s ^ 2) ^ r :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hs1_le_sq r)
      _ = s ^ (2 * r + 1) := by rw [← pow_mul, ← pow_succ']
  have hbase_le : 2 * m * k + 2 ≤ s ^ (2 * r + 2) := by
    calc
      2 * m * k + 2 ≤ 2 * m * k + 2 * k := by nlinarith
      _ = (2 * m + 2) * k := by ring
      _ ≤ s * s ^ (2 * r + 1) := Nat.mul_le_mul (by omega) hk_le_spow
      _ = s ^ (2 * r + 2) := by rw [← pow_succ']
  have hpre_le : h * k ^ h ≤ s ^ (1 + h * (2 * r + 1)) := by
    calc
      h * k ^ h ≤ s * (s ^ (2 * r + 1)) ^ h :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hk_le_spow h)
      _ = s * s ^ (h * (2 * r + 1)) := by rw [← pow_mul, mul_comm (2 * r + 1) h]
      _ = s ^ (1 + h * (2 * r + 1)) := by rw [← pow_succ', add_comm]
  have hexp_le : (m + 2) * m * (s + 1) + 5 ≤ ((m + 2) * m + 5) * (s + 1) := by
    nlinarith
  have hsize_spow : C_deep.size ≤ s ^ (A * (s + 1)) := by
    calc
      C_deep.size ≤ h * k ^ h * (2 * m * k + 2) ^ ((m + 2) * m * (s + 1) + 5) := hcd_size
      _ ≤ s ^ (1 + h * (2 * r + 1)) *
            (s ^ (2 * r + 2)) ^ (((m + 2) * m + 5) * (s + 1)) := by
        refine Nat.mul_le_mul hpre_le ?_
        exact le_trans (Nat.pow_le_pow_left hbase_le _)
          (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hexp_le)
      _ = s ^ (1 + h * (2 * r + 1) + (2 * r + 2) * (((m + 2) * m + 5) * (s + 1))) := by
        rw [← pow_mul, ← pow_add]
      _ ≤ s ^ (A * (s + 1)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have h1 : 1 + h * (2 * r + 1) ≤ (1 + h * (2 * r + 1)) * (s + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
        have h2 :
            (1 + h * (2 * r + 1)) * (s + 1) + (2 * r + 2) * (((m + 2) * m + 5) * (s + 1)) =
              A * (s + 1) := by
          dsimp [A]; ring
        omega
  have hdeep_pow : C_deep.size ^ E ≤ s ^ (C₀ * (s + 1)) := by
    calc
      C_deep.size ^ E ≤ (s ^ (A * (s + 1))) ^ E := Nat.pow_le_pow_left hsize_spow E
      _ = s ^ (C₀ * (s + 1)) := by
        rw [← pow_mul]
        dsimp [C₀]
        ring_nf
  have hss1_le_k : s * (s + 1) ≤ k := by
    calc
      s * (s + 1) ≤ s * (2 * s) := Nat.mul_le_mul_left s (by omega)
      _ = 2 * s ^ 2 := by ring
      _ ≤ m * s ^ 2 := Nat.mul_le_mul_right _ hm2
      _ ≤ m * s ^ r := Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) hr)
      _ ≤ k := hms_le
  have hchoose_lb : s ^ (s + 1) ≤ k.choose (s + 1) :=
    pow_le_choose (by omega : 1 ≤ s) (s + 1) hss1_le_k
  have hs1_pow : s + 1 ≤ (s + 1) ^ (h - 1) :=
    le_self_pow₀ (by omega) (by omega)
  have hshallow_lb : s ^ ((s + 1) * (s + 1)) ≤ C_shallow.numGates := by
    calc
      s ^ ((s + 1) * (s + 1)) = (s ^ (s + 1)) ^ (s + 1) := by rw [pow_mul]
      _ ≤ (s ^ (s + 1)) ^ ((s + 1) ^ (h - 1)) :=
        Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hs1_pow
      _ ≤ (k.choose (s + 1)) ^ ((s + 1) ^ (h - 1)) :=
        Nat.pow_le_pow_left hchoose_lb _
      _ ≤ C_shallow.numGates := hshallow C_shallow hcs_depth hcs_sym hcs_comp
  have hlt_gates : C_deep.size ^ E < C_shallow.numGates := by
    calc
      C_deep.size ^ E ≤ s ^ (C₀ * (s + 1)) := hdeep_pow
      _ < s ^ ((s + 1) * (s + 1)) :=
        Nat.pow_lt_pow_right (by omega : 1 < s)
          (Nat.mul_lt_mul_of_pos_right hC₀_lt (Nat.succ_pos s))
      _ ≤ C_shallow.numGates := hshallow_lb
  exact ⟨hlt_gates, lt_of_lt_of_le hlt_gates C_shallow.numGates_le_size⟩

end TruthMines.Results.NestedSymmetricModularCircuits
