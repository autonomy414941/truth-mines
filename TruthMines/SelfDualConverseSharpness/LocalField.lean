module

public import TruthMines.Core.NumberTheory.Arith.Local.Unramified
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic

/-!
# Non-Archimedean Local Field Infrastructure for Tame Admissible Pairs

For a finite extension `F` of `ℚ_[p]` inside `Qpbar p`, this module develops:
1. Uniformizers `unifInt M`, `unifUnit M`, canonical uniformizer norm `unifNorm M`, and discrete
   valuation `ordUnit M : Mˣ →* Multiplicative ℤ`.
2. Relative residue degree `resDegRel`, relative ramification index `ramIdxRel`, the fundamental
   identity `ramIdxRel hFM * resDegRel hFM = finrank F M` together with Galois inertia-index
   agreement, and `IsTamelyRamified`.
3. `F`-normalized unit-group filtrations `unitGroup0`, `proPUnits`, and `unitFiltrationPlus`
   matching Adrian–Stevens (*Adv. Math.* **502** (2026), §2, p. 7), including Galois equivariance
   and norm/trace compatibility.
4. The Teichmüller prime-to-`p` root-of-unity subgroup `teichmullerSubgroup M ≃* (res M)ˣ` and
   unique multiplicative splitting `Mˣ = ⟨unifUnit M⟩ × teichmullerSubgroup M × U_M^{0+}`.
5. Unconditional existence of level-one additive characters `IsLevelOneChar F ψ_F` and preservation
   of level one under `ψ_M = ψ_F ∘ Tr_{M/F}` for tamely ramified extensions `M / F`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SelfDualConverseSharpness

open TruthMines.Core.NumberTheory.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Classical Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### 1. Uniformizers, discrete valuation, and canonical norm scale -/

section Uniformizer

variable (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]

/-- Chosen uniformizer in the valuation ring `integers M`. -/
def unifInt : integers M :=
  Classical.choose (IsDiscreteValuationRing.exists_irreducible (integers M))

theorem irreducible_unifInt : Irreducible (unifInt M) :=
  Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible (integers M))

theorem unifInt_ne_zero : unifInt M ≠ 0 :=
  (irreducible_unifInt M).ne_zero

theorem coe_unifInt_ne_zero : ((unifInt M : integers M) : M) ≠ 0 :=
  fun h => unifInt_ne_zero M (Subtype.ext h)

theorem maximalIdeal_eq_span_unifInt :
    maximalIdeal (integers M) = Ideal.span {unifInt M} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer (unifInt M)).mp (irreducible_unifInt M)

/-- Chosen uniformizer viewed as an element of `Mˣ`. -/
def unifUnit : Mˣ :=
  Units.mk0 ((unifInt M : integers M) : M) (coe_unifInt_ne_zero M)

@[simp]
theorem val_unifUnit : ((unifUnit M : Mˣ) : M) = ((unifInt M : integers M) : M) := rfl

/-- Canonical norm `‖ϖ_M‖ ∈ (0, 1)` of any uniformizer of `M`. -/
def unifNorm : ℝ :=
  ‖((unifInt M : integers M) : M)‖

@[simp]
theorem norm_unifInt : ‖unifInt M‖ = unifNorm M := rfl

@[simp]
theorem norm_coe_unifInt : ‖((unifInt M : integers M) : M)‖ = unifNorm M := rfl

@[simp]
theorem norm_val_unifUnit : ‖((unifUnit M : Mˣ) : M)‖ = unifNorm M := rfl

theorem unifNorm_pos : 0 < unifNorm M :=
  norm_pos_iff.mpr (coe_unifInt_ne_zero M)

theorem unifNorm_lt_one : unifNorm M < 1 := by
  have hm : unifInt M ∈ maximalIdeal (integers M) := by
    rw [maximalIdeal_eq_span_unifInt M]
    exact Ideal.mem_span_singleton_self _
  exact mem_maximalIdeal_iff_norm.mp hm

theorem unifNorm_ne_zero : unifNorm M ≠ 0 :=
  (unifNorm_pos M).ne'

theorem one_lt_inv_unifNorm : 1 < (unifNorm M)⁻¹ :=
  (one_lt_inv₀ (unifNorm_pos M)).mpr (unifNorm_lt_one M)

theorem exists_unit_mul_unif_zpow (x : Mˣ) :
    ∃ (n : ℤ) (u : (integers M)ˣ),
      (x : M) = ((u : integers M) : M) * (unifUnit M : M) ^ n := by
  obtain ⟨n, u, hx⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      (K := M) (irreducible_unifInt M) x.ne_zero
  exact ⟨n, u, hx⟩

theorem norm_unit_mul_unif_zpow (u : (integers M)ˣ) (n : ℤ) :
    ‖((u : integers M) : M) * (unifUnit M : M) ^ n‖ = unifNorm M ^ n := by
  rw [norm_mul, norm_coe_unit, one_mul, norm_zpow, norm_val_unifUnit]

theorem zpow_unifNorm_inj {m n : ℤ} (h : unifNorm M ^ m = unifNorm M ^ n) : m = n := by
  have hinv := one_lt_inv_unifNorm M
  have h' : ((unifNorm M)⁻¹) ^ (-m) = ((unifNorm M)⁻¹) ^ (-n) := by
    rw [inv_zpow, zpow_neg, inv_inv, inv_zpow, zpow_neg, inv_inv, h]
  exact neg_injective ((zpow_right_strictMono₀ hinv).injective h')

theorem zpow_unifNorm_anti_iff {m n : ℤ} :
    unifNorm M ^ m ≤ unifNorm M ^ n ↔ n ≤ m := by
  have hinv := one_lt_inv_unifNorm M
  calc
    unifNorm M ^ m ≤ unifNorm M ^ n ↔ (unifNorm M ^ n)⁻¹ ≤ (unifNorm M ^ m)⁻¹ :=
      (inv_le_inv₀ (zpow_pos (unifNorm_pos M) n) (zpow_pos (unifNorm_pos M) m)).symm
    _ ↔ ((unifNorm M)⁻¹) ^ n ≤ ((unifNorm M)⁻¹) ^ m := by rw [inv_zpow, inv_zpow]
    _ ↔ n ≤ m := zpow_le_zpow_iff_right₀ hinv

/-- Raw integer exponent chosen from `exists_unit_mul_unif_zpow`. -/
def ordInt (x : Mˣ) : ℤ :=
  Classical.choose (exists_unit_mul_unif_zpow M x)

theorem norm_eq_unifNorm_zpow (x : Mˣ) :
    ‖(x : M)‖ = unifNorm M ^ ordInt M x := by
  obtain ⟨u, hu⟩ := Classical.choose_spec (exists_unit_mul_unif_zpow M x)
  exact (congrArg Norm.norm hu).trans (norm_unit_mul_unif_zpow M u (ordInt M x))

/-- Discrete valuation homomorphism `Mˣ →* Multiplicative ℤ` normalized so `ordUnit(ϖ_M) = 1`. -/
def ordUnit : Mˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (ordInt M x)
  map_one' := by
    change Multiplicative.ofAdd (ordInt M 1) = Multiplicative.ofAdd (0 : ℤ)
    congr 1
    apply zpow_unifNorm_inj M
    rw [← norm_eq_unifNorm_zpow M 1, Units.val_one, norm_one, zpow_zero]
  map_mul' x y := by
    change Multiplicative.ofAdd (ordInt M (x * y)) = Multiplicative.ofAdd (ordInt M x + ordInt M y)
    congr 1
    apply zpow_unifNorm_inj M
    rw [← norm_eq_unifNorm_zpow M (x * y), Units.val_mul, norm_mul,
      norm_eq_unifNorm_zpow M x, norm_eq_unifNorm_zpow M y,
      ← zpow_add₀ (unifNorm_ne_zero M)]

@[simp]
theorem toAdd_ordUnit (x : Mˣ) : (ordUnit M x).toAdd = ordInt M x := rfl

@[simp]
theorem ordInt_mul (x y : Mˣ) : ordInt M (x * y) = ordInt M x + ordInt M y := by
  rw [← toAdd_ordUnit, map_mul, toAdd_mul, toAdd_ordUnit, toAdd_ordUnit]

@[simp]
theorem ordInt_inv (x : Mˣ) : ordInt M x⁻¹ = -ordInt M x := by
  rw [← toAdd_ordUnit, map_inv, toAdd_inv, toAdd_ordUnit]

@[simp]
theorem ordInt_zpow (x : Mˣ) (n : ℤ) : ordInt M (x ^ n) = n * ordInt M x := by
  rw [← toAdd_ordUnit, map_zpow, toAdd_zpow, smul_eq_mul, toAdd_ordUnit]

@[simp]
theorem ordInt_pow (x : Mˣ) (n : ℕ) : ordInt M (x ^ n) = (n : ℤ) * ordInt M x := by
  simpa using ordInt_zpow M x n

@[simp]
theorem ordInt_unifUnit : ordInt M (unifUnit M) = 1 := by
  apply zpow_unifNorm_inj M
  rw [← norm_eq_unifNorm_zpow M (unifUnit M), zpow_one, norm_val_unifUnit]

theorem ordInt_eq_zero_iff (x : Mˣ) : ordInt M x = 0 ↔ ‖(x : M)‖ = 1 := by
  rw [norm_eq_unifNorm_zpow M x]
  refine ⟨fun h => by rw [h, zpow_zero], fun h => zpow_unifNorm_inj M (by simpa using h)⟩

theorem ordInt_nonneg_iff (x : Mˣ) : 0 ≤ ordInt M x ↔ ‖(x : M)‖ ≤ 1 := by
  rw [norm_eq_unifNorm_zpow M x, ← zpow_zero (unifNorm M), zpow_unifNorm_anti_iff]

theorem ordInt_pos_iff (x : Mˣ) : 0 < ordInt M x ↔ ‖(x : M)‖ < 1 := by
  constructor
  · intro h
    exact lt_of_le_of_ne ((ordInt_nonneg_iff M x).mp h.le)
      (fun hn => h.ne' ((ordInt_eq_zero_iff M x).mpr hn))
  · intro h
    have hle := (ordInt_nonneg_iff M x).mpr h.le
    have hne : ordInt M x ≠ 0 := fun h0 => h.ne ((ordInt_eq_zero_iff M x).mp h0)
    omega

end Uniformizer

/-! ### 2. Relative residue degree, ramification index, and tame ramification -/

section AbstractTotRam

private theorem abstract_finrank_eq_of_totRam
    {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L] [FiniteDimensional K L]
    (h_unram_K : UnramNorm p K) (π : L) {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1)
    (hπ_norm : ‖π‖ = r)
    (h_disc : ∀ x : L, x ≠ 0 → ∃ n : ℤ, ‖x‖ = r ^ n)
    (hres_surj : Function.Surjective (algebraMap (res K) (res L)))
    (hp_K : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {e' : ℕ} (hr_pow : r ^ e' = (p : ℝ)⁻¹) :
    Module.finrank K L = e' := by
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp (hπ_norm.trans_ne hr_ne)
  have hr_inj : ∀ {m n : ℤ}, r ^ m = r ^ n → m = n := by
    intro m n h
    have hinv : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr_lt
    have h' : (r⁻¹) ^ (-m) = (r⁻¹) ^ (-n) := by
      rw [inv_zpow, zpow_neg, inv_inv, inv_zpow, zpow_neg, inv_inv, h]
    exact neg_injective ((zpow_right_strictMono₀ hinv).injective h')
  have hr_anti : ∀ {m n : ℤ}, r ^ m ≤ r ^ n ↔ n ≤ m := by
    intro m n
    have hinv : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr_lt
    calc
      r ^ m ≤ r ^ n ↔ (r ^ n)⁻¹ ≤ (r ^ m)⁻¹ :=
        (inv_le_inv₀ (zpow_pos hr_pos n) (zpow_pos hr_pos m)).symm
      _ ↔ (r⁻¹) ^ n ≤ (r⁻¹) ^ m := by rw [inv_zpow, inv_zpow]
      _ ↔ n ≤ m := zpow_le_zpow_iff_right₀ hinv
  -- 1) Linear independence
  have h_li : LinearIndependent K (fun i : Fin e' => π ^ (i : ℕ)) := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    by_contra hci
    obtain ⟨k, hk_s, hk_max⟩ :=
      s.exists_max_image (fun j => ‖algebraMap K L (c j) * π ^ (j : ℕ)‖) ⟨i, hi⟩
    have hpos_term : ∀ j : Fin e', c j ≠ 0 → 0 < ‖algebraMap K L (c j) * π ^ (j : ℕ)‖ := by
      intro j hcj
      rw [norm_mul, norm_algebraMap', norm_pow, hπ_norm]
      exact mul_pos (norm_pos_iff.mpr hcj) (pow_pos hr_pos _)
    have hck_ne : c k ≠ 0 := by
      intro h0
      have hmax0 := hk_max i hi
      simp only [h0, map_zero, zero_mul, norm_zero] at hmax0
      linarith [hpos_term i hci]
    have hstrict : ∀ j ∈ s.erase k,
        ‖algebraMap K L (c j) * π ^ (j : ℕ)‖ < ‖algebraMap K L (c k) * π ^ (k : ℕ)‖ := by
      intro j hj
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      apply lt_of_le_of_ne (hk_max j (Finset.mem_erase.mp hj).2)
      by_cases hcj : c j = 0
      · rw [hcj, map_zero, zero_mul, norm_zero]
        exact (hpos_term k hck_ne).ne
      · intro heq
        obtain ⟨nj, hnj⟩ := h_unram_K (c j) hcj
        obtain ⟨nk, hnk⟩ := h_unram_K (c k) hck_ne
        have hp_zpow : ∀ n : ℤ, (p : ℝ) ^ n = r ^ (-(n * (e' : ℤ))) := by
          intro n
          have hp1 : (p : ℝ) = (r ^ e')⁻¹ := by rw [hr_pow, inv_inv]
          rw [hp1, inv_zpow, ← zpow_natCast r e', ← zpow_mul, ← zpow_neg, mul_comm (e' : ℤ) n]
        rw [norm_mul, norm_algebraMap', hnj, norm_pow, hπ_norm, hp_zpow nj,
          ← zpow_natCast r (j : ℕ), ← zpow_add₀ hr_ne,
          norm_mul, norm_algebraMap', hnk, norm_pow, hπ_norm, hp_zpow nk,
          ← zpow_natCast r (k : ℕ), ← zpow_add₀ hr_ne] at heq
        have hexp := hr_inj heq
        have hmod := congrArg (· % (e' : ℤ)) hexp
        have hm1 : (-(nj * (e' : ℤ)) + (j : ℤ)) % (e' : ℤ) = (j : ℤ) := by
          rw [neg_mul_eq_neg_mul, add_comm, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr j.isLt)]
        have hm2 : (-(nk * (e' : ℤ)) + (k : ℤ)) % (e' : ℤ) = (k : ℤ) := by
          rw [neg_mul_eq_neg_mul, add_comm, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr k.isLt)]
        rw [hm1, hm2] at hmod
        exact hjk (Fin.ext (Int.ofNat.inj hmod))
    have hsum_erase :
        algebraMap K L (c k) * π ^ (k : ℕ) =
          - ∑ j ∈ s.erase k, algebraMap K L (c j) * π ^ (j : ℕ) := by
      have hs : ∑ j ∈ s, algebraMap K L (c j) * π ^ (j : ℕ) = 0 := by
        simpa [Algebra.smul_def] using hsum
      rw [← Finset.add_sum_erase s _ hk_s] at hs
      exact eq_neg_of_add_eq_zero_left hs
    have hbound :
        ‖∑ j ∈ s.erase k, algebraMap K L (c j) * π ^ (j : ℕ)‖ <
          ‖algebraMap K L (c k) * π ^ (k : ℕ)‖ := by
      rcases (s.erase k).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.sum_empty, norm_zero]
        exact hpos_term k hck_ne
      · obtain ⟨m, hm, hm_max⟩ :=
          (s.erase k).exists_max_image (fun j => ‖algebraMap K L (c j) * π ^ (j : ℕ)‖) hne
        exact lt_of_le_of_lt
          (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hm_max)
          (hstrict m hm)
    rw [hsum_erase, norm_neg] at hbound
    exact lt_irrefl _ hbound
  have hle_deg : e' ≤ Module.finrank K L := by
    simpa using h_li.fintype_card_le_finrank
  -- 2) Spanning via closed subspace V ≤ L
  let V : Submodule K L := Submodule.span K (Set.range fun i : Fin e' => π ^ (i : ℕ))
  have hstep_e : ∀ y : L, ‖y‖ ≤ 1 → ∃ v ∈ V, ‖y - v‖ ≤ (p : ℝ)⁻¹ := by
    suffices hstep : ∀ (k : ℕ), k ≤ e' → ∀ y : L, ‖y‖ ≤ 1 → ∃ v ∈ V, ‖y - v‖ ≤ r ^ k by
      intro y hy
      obtain ⟨v, hv, hyv⟩ := hstep e' le_rfl y hy
      exact ⟨v, hv, hyv.trans_eq hr_pow⟩
    intro k
    induction k with
    | zero =>
      intro _ y hy
      exact ⟨0, V.zero_mem, by simpa using hy⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨v, hv, hyv⟩ := ih (Nat.le_of_succ_le hk) y hy
      have hk_lt : k < e' := Nat.lt_of_succ_le hk
      by_cases hstrict : ‖y - v‖ ≤ r ^ (k + 1)
      · exact ⟨v, hv, hstrict⟩
      · have hgt : r ^ (k + 1) < ‖y - v‖ := lt_of_not_ge hstrict
        have hdiff_ne : y - v ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hgt
          exact not_le_of_gt hgt (pow_nonneg hr_pos.le _)
        obtain ⟨n_ord, hn_ord⟩ := h_disc (y - v) hdiff_ne
        have hd_norm : ‖y - v‖ = r ^ k := by
          have h1 : (k : ℤ) ≤ n_ord := by
            rw [← hr_anti, zpow_natCast, ← hn_ord]
            exact hyv
          have h2 : n_ord < ((k + 1 : ℕ) : ℤ) := by
            by_contra! hge
            have hle' := hr_anti.mpr hge
            rw [← hn_ord, zpow_natCast] at hle'
            linarith
          have hord : n_ord = (k : ℤ) := by omega
          rw [hn_ord, hord, zpow_natCast]
        let q_el : L := (y - v) * (π ^ k)⁻¹
        have hq_norm : ‖q_el‖ = 1 := by
          change ‖(y - v) * (π ^ k)⁻¹‖ = 1
          rw [norm_mul, norm_inv, norm_pow, hπ_norm, hd_norm]
          exact mul_inv_cancel₀ (pow_ne_zero k hr_ne)
        let q_int : integers L := ⟨q_el, hq_norm.le⟩
        obtain ⟨a_res, ha_res⟩ := hres_surj (residue (integers L) q_int)
        obtain ⟨a_int, rfl⟩ := residue_surjective a_res
        have ha_diff : ‖q_el - algebraMap K L (a_int : K)‖ < 1 := by
          have hres_eq : residue (integers L) q_int =
              residue (integers L) (algebraMap (integers K) (integers L) a_int) := by
            rw [← ResidueField.algebraMap_residue, ha_res]
          exact residue_eq_iff_norm.mp hres_eq
        have ha_le : ‖q_el - algebraMap K L (a_int : K)‖ ≤ r := by
          by_cases h0 : q_el - algebraMap K L (a_int : K) = 0
          · rw [h0, norm_zero]; exact hr_pos.le
          · obtain ⟨m_ord, hm_ord⟩ := h_disc _ h0
            have hm_pos : (1 : ℤ) ≤ m_ord := by
              by_contra! hm_le
              have hge1 : r ^ (0 : ℤ) ≤ r ^ m_ord := hr_anti.mpr (by omega)
              rw [zpow_zero, ← hm_ord] at hge1
              linarith
            have hle1 : r ^ m_ord ≤ r ^ (1 : ℤ) := hr_anti.mpr hm_pos
            rwa [zpow_one, ← hm_ord] at hle1
        refine ⟨v + (a_int : K) • π ^ k,
          V.add_mem hv (V.smul_mem _ (Submodule.subset_span ⟨⟨k, hk_lt⟩, rfl⟩)), ?_⟩
        have hqk : q_el * π ^ k = y - v :=
          inv_mul_cancel_right₀ (pow_ne_zero k hπ_ne) (y - v)
        have hcalc : y - (v + (a_int : K) • π ^ k) =
            (q_el - algebraMap K L (a_int : K)) * π ^ k := by
          rw [Algebra.smul_def, sub_mul, hqk]
          ring
        rw [hcalc, norm_mul, norm_pow, hπ_norm, pow_succ]
        exact (mul_le_mul_of_nonneg_right ha_le (pow_nonneg hr_pos.le k)).trans_eq (mul_comm _ _)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ne_K : (p : K) ≠ 0 :=
    norm_ne_zero_iff.mp (hp_K.trans_ne (inv_ne_zero hp_pos.ne'))
  have hiter : ∀ (m : ℕ) (y : L), ‖y‖ ≤ 1 → ∃ v ∈ V, ‖y - v‖ ≤ ((p : ℝ)⁻¹) ^ m := by
    intro m
    induction m with
    | zero =>
      intro y hy
      exact ⟨0, V.zero_mem, by simpa using hy⟩
    | succ m ih =>
      intro y hy
      obtain ⟨v, hv, hyv⟩ := ih y hy
      have hy1_norm : ‖(((p : K) ^ m)⁻¹) • (y - v)‖ ≤ 1 := by
        rw [Algebra.smul_def, norm_mul, norm_algebraMap', norm_inv, norm_pow, hp_K]
        exact (inv_mul_le_one₀ (pow_pos (inv_pos.mpr hp_pos) m)).mpr hyv
      obtain ⟨v1, hv1, hyv1⟩ := hstep_e ((((p : K) ^ m)⁻¹) • (y - v)) hy1_norm
      refine ⟨v + ((p : K) ^ m) • v1, V.add_mem hv (V.smul_mem _ hv1), ?_⟩
      have hcalc : y - (v + ((p : K) ^ m) • v1) =
          ((p : K) ^ m) • (((((p : K) ^ m)⁻¹) • (y - v)) - v1) := by
        rw [smul_sub, ← mul_smul, mul_inv_cancel₀ (pow_ne_zero m hp_ne_K), one_smul]
        abel
      rw [hcalc, Algebra.smul_def, norm_mul, norm_algebraMap', norm_pow, hp_K, pow_succ]
      exact mul_le_mul_of_nonneg_left hyv1 (pow_nonneg (inv_nonneg.mpr hp_pos.le) m)
  have hV_closed : IsClosed (V : Set L) := V.closed_of_finiteDimensional
  have hV_top : V = ⊤ := by
    rw [eq_top_iff]
    intro y _
    by_cases hy0 : y = 0
    · rw [hy0]; exact V.zero_mem
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖((p : K) ^ m : K)‖ * ‖y‖ ≤ 1 := by
      have hp_lt : ‖(p : K)‖ < 1 := by
        rw [hp_K]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hy0)) hp_lt
      refine ⟨m, ?_⟩
      rw [norm_pow]
      calc
        ‖(p : K)‖ ^ m * ‖y‖ ≤ (‖y‖)⁻¹ * ‖y‖ :=
          mul_le_mul_of_nonneg_right hm.le (norm_nonneg y)
        _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)
    have hz_norm : ‖((p : K) ^ m) • y‖ ≤ 1 := by
      rw [Algebra.smul_def, norm_mul, norm_algebraMap']
      exact hm
    choose vm hvm_mem hvm_dist using fun n : ℕ => hiter n (((p : K) ^ m) • y) hz_norm
    have hlim : Tendsto vm atTop (𝓝 (((p : K) ^ m) • y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_inv_lt : (p : ℝ)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by rw [norm_sub_rev]; exact hvm_dist n)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp_pos.le) h_inv_lt)
    have hz_in_V : ((p : K) ^ m) • y ∈ V :=
      hV_closed.mem_of_tendsto hlim (Eventually.of_forall hvm_mem)
    have hy_eq : y = (((p : K) ^ m)⁻¹) • (((p : K) ^ m) • y) := by
      rw [← mul_smul, inv_mul_cancel₀ (pow_ne_zero m hp_ne_K), one_smul]
    rw [hy_eq]
    exact V.smul_mem _ hz_in_V
  have hge_deg : Module.finrank K L ≤ e' := by
    calc
      Module.finrank K L = Module.finrank K V := by rw [hV_top, finrank_top]
      _ ≤ (Set.range fun i : Fin e' => π ^ (i : ℕ)).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin e') := by rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = e' := Fintype.card_fin e'
  exact le_antisymm hge_deg hle_deg

end AbstractTotRam

section Ramification

theorem ordInt_p_eq_relIndex_inertia (M : IntermediateField ℚ_[p] (Qpbar p))
    [FiniteDimensional ℚ_[p] M] :
    ordInt M (Units.mk0 (p : M) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) =
      (M.fixingSubgroup.relIndex (inertia p) : ℤ) := by
  let pU : Mˣ := Units.mk0 (p : M) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have he_pos : 0 < ordInt M pU := (ordInt_pos_iff M pU).mpr (norm_p_lt_one p M)
  obtain ⟨e', he'⟩ := Int.eq_ofNat_of_zero_le he_pos.le
  have hunif_pow : unifNorm M ^ e' = (p : ℝ)⁻¹ := by
    have h1 := norm_eq_unifNorm_zpow M pU
    rw [he', zpow_natCast] at h1
    exact h1.symm.trans (norm_p p M)
  let H₀ : Subgroup (GQp p) := M.fixingSubgroup ⊔ inertia p
  have hM_closed : IsClosed (M.fixingSubgroup : Set (GQp p)) :=
    InfiniteGalois.fixingSubgroup_isClosed M
  have hM_fin : M.fixingSubgroup.FiniteIndex :=
    ⟨by rw [← finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
  have hM_open : IsOpen (M.fixingSubgroup : Set (GQp p)) :=
    M.fixingSubgroup.isOpen_of_isClosed_of_finiteIndex hM_closed
  have hH₀_closed : IsClosed (H₀ : Set (GQp p)) :=
    Subgroup.isClosed_of_isOpen H₀ (Subgroup.isOpen_mono le_sup_left hM_open)
  let M₀ : IntermediateField ℚ_[p] (Qpbar p) := fixedField H₀
  have hfix_M₀ : M₀.fixingSubgroup = H₀ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H₀, hH₀_closed⟩
  have hM₀_le_M : M₀ ≤ M := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, mem_fixedField_iff]
    intro g hg
    exact (mem_fixedField_iff H₀ x).mp hx g ((le_sup_left : M.fixingSubgroup ≤ H₀) hg)
  have hM₀_unram : M₀ ≤ unram p := by
    rw [le_unram_iff, hfix_M₀]
    exact le_sup_right
  have : FiniteDimensional ℚ_[p] M₀ :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hM₀_le_M).toLinearMap
      (IntermediateField.inclusion hM₀_le_M).injective
  have hf_M₀ : Module.finrank ℚ_[p] M₀ = Module.finrank (res ℚ_[p]) (res M) := by
    rw [finrank_eq_fixingSubgroup_index, hfix_M₀, index_fixingSubgroup_sup_inertia]
  have hf_res_M₀ : Module.finrank (res ℚ_[p]) (res M₀) = Module.finrank ℚ_[p] M₀ :=
    le_unram_iff_finrank_res.mp hM₀_unram
  let _ := inclusionAlgebra hM₀_le_M
  have : FiniteDimensional M₀ M := Module.Finite.of_restrictScalars_finite ℚ_[p] M₀ M
  have hdeg_MM₀ : Module.finrank M₀ M = M.fixingSubgroup.relIndex (inertia p) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Module.finrank ℚ_[p] M₀ from Module.finrank_pos)
    rw [mul_comm, Module.finrank_mul_finrank ℚ_[p] M₀ M, hf_M₀, ← relIndex_inertia_mul_finrank M,
      mul_comm]
  have hres_MM₀ : Module.finrank (res M₀) (res M) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < Module.finrank (res ℚ_[p]) (res M₀) from Module.finrank_pos)
    rw [Module.finrank_mul_finrank (res ℚ_[p]) (res M₀) (res M), mul_one, hf_res_M₀, hf_M₀]
  have hres_surj : Function.Surjective (algebraMap (res M₀) (res M)) := by
    intro y
    have htop : LinearMap.range (Algebra.linearMap (res M₀) (res M)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (RingHom.injective _), hres_MM₀, Module.finrank_self]
    exact LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top)
  have he_eq : Module.finrank M₀ M = e' :=
    abstract_finrank_eq_of_totRam (K := M₀) (L := M) (unramNorm_iff.mpr hM₀_unram)
      ((unifUnit M : M)) (unifNorm_pos M) (unifNorm_lt_one M) (norm_val_unifUnit M)
      (fun x hx => ⟨ordInt M (Units.mk0 x hx), norm_eq_unifNorm_zpow M (Units.mk0 x hx)⟩)
      hres_surj (norm_p p M₀) hunif_pow
  rw [he', ← he_eq, hdeg_MM₀]

theorem unifNorm_pow_relIndex_inertia (M : IntermediateField ℚ_[p] (Qpbar p))
    [FiniteDimensional ℚ_[p] M] :
    unifNorm M ^ (M.fixingSubgroup.relIndex (inertia p)) = (p : ℝ)⁻¹ := by
  let pU : Mˣ := Units.mk0 (p : M) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have h := norm_eq_unifNorm_zpow M pU
  rw [ordInt_p_eq_relIndex_inertia M, zpow_natCast] at h
  exact h.symm.trans (norm_p p M)

/-- Relative residue degree `f(M | F) = [res M : res F]` for `hFM : F ≤ M`. -/
def resDegRel {F M : IntermediateField ℚ_[p] (Qpbar p)} (hFM : F ≤ M) : ℕ :=
  letI := inclusionAlgebra hFM
  Module.finrank (res F) (res M)

/-- Relative ramification index `e(M | F)` for `hFM : F ≤ M`. -/
def ramIdxRel {F M : IntermediateField ℚ_[p] (Qpbar p)} (_hFM : F ≤ M) : ℕ :=
  (M.fixingSubgroup.subgroupOf (inertia p)).relIndex
    (F.fixingSubgroup.subgroupOf (inertia p))

theorem ramIdxRel_mul_relIndex_inertia {F M : IntermediateField ℚ_[p] (Qpbar p)} (hFM : F ≤ M) :
    ramIdxRel hFM * F.fixingSubgroup.relIndex (inertia p) =
      M.fixingSubgroup.relIndex (inertia p) := by
  have hle : M.fixingSubgroup.subgroupOf (inertia p) ≤
      F.fixingSubgroup.subgroupOf (inertia p) :=
    Subgroup.subgroupOf_mono (inertia p) (IntermediateField.fixingSubgroup_antitone hFM)
  exact Subgroup.relIndex_mul_index hle

theorem ramIdxRel_mul_resDegRel {F M : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M] (hFM : F ≤ M) :
    let _ := inclusionAlgebra hFM
    ramIdxRel hFM * resDegRel hFM = Module.finrank F M := by
  let _ := inclusionAlgebra hFM
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ_[p] F M
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Module.finrank ℚ_[p] F from Module.finrank_pos)
  rw [Module.finrank_mul_finrank ℚ_[p] F M, ← relIndex_inertia_mul_finrank F,
    ← relIndex_inertia_mul_finrank M, ← ramIdxRel_mul_relIndex_inertia hFM]
  have hres : Module.finrank (res ℚ_[p]) (res F) * resDegRel hFM =
      Module.finrank (res ℚ_[p]) (res M) :=
    Module.finrank_mul_finrank (res ℚ_[p]) (res F) (res M)
  calc
    (F.fixingSubgroup.relIndex (inertia p) * Module.finrank (res ℚ_[p]) (res F)) *
        (ramIdxRel hFM * resDegRel hFM)
      = (ramIdxRel hFM * F.fixingSubgroup.relIndex (inertia p)) *
          (Module.finrank (res ℚ_[p]) (res F) * resDegRel hFM) := by ring
    _ = (ramIdxRel hFM * F.fixingSubgroup.relIndex (inertia p)) *
          Module.finrank (res ℚ_[p]) (res M) := by rw [hres]

theorem ramIdxRel_pos {F M : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M] (hFM : F ≤ M) :
    0 < ramIdxRel hFM := by
  let _ := inclusionAlgebra hFM
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ_[p] F M
  have h := ramIdxRel_mul_resDegRel hFM
  have hpos : 0 < Module.finrank F M := Module.finrank_pos
  rw [← h] at hpos
  exact Nat.pos_of_mul_pos_right hpos

theorem resDegRel_pos {F M : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M] (hFM : F ≤ M) :
    0 < resDegRel hFM := by
  let _ := inclusionAlgebra hFM
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ_[p] F M
  have h := ramIdxRel_mul_resDegRel hFM
  have hpos : 0 < Module.finrank F M := Module.finrank_pos
  rw [← h] at hpos
  exact Nat.pos_of_mul_pos_left hpos

theorem unifNorm_pow_ramIdxRel {F M : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M] (hFM : F ≤ M) :
    unifNorm M ^ ramIdxRel hFM = unifNorm F := by
  have heF_pos : 0 < F.fixingSubgroup.relIndex (inertia p) := by
    have h := relIndex_inertia_mul_finrank F
    have hpos : 0 < Module.finrank ℚ_[p] F := Module.finrank_pos
    rw [← h] at hpos
    exact Nat.pos_of_mul_pos_right hpos
  have hpow : (unifNorm M ^ ramIdxRel hFM) ^ F.fixingSubgroup.relIndex (inertia p) =
      unifNorm F ^ F.fixingSubgroup.relIndex (inertia p) := by
    rw [← pow_mul, ramIdxRel_mul_relIndex_inertia hFM,
      unifNorm_pow_relIndex_inertia M, unifNorm_pow_relIndex_inertia F]
  exact (pow_left_inj₀ (pow_nonneg (unifNorm_pos M).le _) (unifNorm_pos F).le heF_pos.ne').mp hpow

theorem ordInt_map_unifUnit {F M : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M] (hFM : F ≤ M) :
    ordInt M (Units.map (IntermediateField.inclusion hFM).toRingHom.toMonoidHom (unifUnit F)) =
      (ramIdxRel hFM : ℤ) := by
  apply zpow_unifNorm_inj M
  rw [← norm_eq_unifNorm_zpow M, zpow_natCast, unifNorm_pow_ramIdxRel hFM]
  change ‖((unifUnit F : F) : Qpbar p)‖ = unifNorm F
  exact norm_val_unifUnit F

theorem ramIdxRel_mul_ramIdxRel {F L M : IntermediateField ℚ_[p] (Qpbar p)}
    (hFL : F ≤ L) (hLM : L ≤ M) :
    ramIdxRel hLM * ramIdxRel hFL = ramIdxRel (hFL.trans hLM) := by
  have h1 : M.fixingSubgroup.subgroupOf (inertia p) ≤ L.fixingSubgroup.subgroupOf (inertia p) :=
    Subgroup.subgroupOf_mono (inertia p) (IntermediateField.fixingSubgroup_antitone hLM)
  have h2 : L.fixingSubgroup.subgroupOf (inertia p) ≤ F.fixingSubgroup.subgroupOf (inertia p) :=
    Subgroup.subgroupOf_mono (inertia p) (IntermediateField.fixingSubgroup_antitone hFL)
  exact Subgroup.relIndex_mul_relIndex _ _ _ h1 h2

theorem localResCard_eq_pow_resDegRel {F M : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M] (hFM : F ≤ M) :
    localResCard M = localResCard F ^ resDegRel hFM := by
  let _ := inclusionAlgebra hFM
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ_[p] F M
  dsimp [localResCard, resDegRel]
  exact Module.natCard_eq_pow_finrank (K := res F) (V := res M)

/-- `M / F` is tamely ramified when `p` does not divide `e(M | F)`. -/
def IsTamelyRamified {F M : IntermediateField ℚ_[p] (Qpbar p)} (hFM : F ≤ M) : Prop :=
  ¬ p ∣ ramIdxRel hFM

theorem isTamelyRamified_trans {F L M : IntermediateField ℚ_[p] (Qpbar p)}
    (hFL : F ≤ L) (hLM : L ≤ M)
    (h1 : IsTamelyRamified hFL) (h2 : IsTamelyRamified hLM) :
    IsTamelyRamified (hFL.trans hLM) := by
  dsimp [IsTamelyRamified] at *
  rw [← ramIdxRel_mul_ramIdxRel hFL hLM]
  exact fun hd => ((Fact.out : p.Prime).dvd_mul.mp hd).elim h2 h1

end Ramification

/-! ### 3. `F`-normalized unit-group filtrations -/

section Filtrations

variable (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F]
variable (M : IntermediateField ℚ_[p] (Qpbar p))

omit [FiniteDimensional ℚ_[p] F] in
theorem norm_one_of_norm_sub_one_lt {K : Type*} [NormedField K] [IsUltrametricDist K]
    {u : K} (hu : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have heq : u = 1 + (u - 1) := by ring
  rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hu.ne'),
    norm_one, max_eq_left hu.le]

/-- Full unit subgroup `U_M^0 = 𝒪_Mˣ = { u ∈ Mˣ : ‖u‖ = 1 }`. -/
def unitGroup0 : Subgroup Mˣ where
  carrier := { u : Mˣ | ‖(u : M)‖ = 1 }
  one_mem' := by change ‖((1 : Mˣ) : M)‖ = 1; simp
  mul_mem' {u v} hu hv := by
    change ‖((u * v : Mˣ) : M)‖ = 1
    rw [Units.val_mul, norm_mul, hu, hv, mul_one]
  inv_mem' {u} hu := by
    change ‖((u⁻¹ : Mˣ) : M)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]

/-- Principal pro-`p` unit subgroup `U_M^{0+} = 1 + 𝒫_M^1 = { u ∈ Mˣ : ‖u - 1‖ < 1 }`. -/
def proPUnits : Subgroup Mˣ where
  carrier := { u : Mˣ | ‖(u : M) - 1‖ < 1 }
  one_mem' := by change ‖((1 : Mˣ) : M) - 1‖ < 1; simp
  mul_mem' {u v} hu hv := by
    change ‖((u * v : Mˣ) : M) - 1‖ < 1
    have hsplit : ((u * v : Mˣ) : M) - 1 = ((u : M) - 1) * (v : M) + ((v : M) - 1) := by
      rw [Units.val_mul]; ring
    have hnv : ‖(v : M)‖ = 1 := norm_one_of_norm_sub_one_lt hv
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hv)
    rw [norm_mul, hnv, mul_one]
    exact hu
  inv_mem' {u} hu := by
    change ‖((u⁻¹ : Mˣ) : M) - 1‖ < 1
    have hnu : ‖(u : M)‖ = 1 := norm_one_of_norm_sub_one_lt hu
    have hsplit : ((u⁻¹ : Mˣ) : M) - 1 = -(((u : M) - 1) * ((u⁻¹ : Mˣ) : M)) := by
      rw [Units.val_inv_eq_inv_val, sub_mul, mul_inv_cancel₀ u.ne_zero, one_mul, neg_sub]
    rw [hsplit, norm_neg, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hnu, inv_one, mul_one]
    exact hu

/-- `F`-normalized strict unit filtration `U_M^{r+} = 1 + 𝒫_M^{r+}` (`r ≥ 0`). -/
def unitFiltrationPlus (r : ℝ) (hr : 0 ≤ r) : Subgroup Mˣ where
  carrier := { u : Mˣ | ‖(u : M) - 1‖ < unifNorm F ^ r }
  one_mem' := by
    change ‖((1 : Mˣ) : M) - 1‖ < unifNorm F ^ r
    simp [Real.rpow_pos_of_pos (unifNorm_pos F) r]
  mul_mem' {u v} hu hv := by
    change ‖((u * v : Mˣ) : M) - 1‖ < unifNorm F ^ r
    have hle1 : unifNorm F ^ r ≤ 1 :=
      Real.rpow_le_one (unifNorm_pos F).le (unifNorm_lt_one F).le hr
    have hnv : ‖(v : M)‖ = 1 := norm_one_of_norm_sub_one_lt (lt_of_lt_of_le hv hle1)
    have hsplit : ((u * v : Mˣ) : M) - 1 = ((u : M) - 1) * (v : M) + ((v : M) - 1) := by
      rw [Units.val_mul]; ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hv)
    rw [norm_mul, hnv, mul_one]
    exact hu
  inv_mem' {u} hu := by
    change ‖((u⁻¹ : Mˣ) : M) - 1‖ < unifNorm F ^ r
    have hle1 : unifNorm F ^ r ≤ 1 :=
      Real.rpow_le_one (unifNorm_pos F).le (unifNorm_lt_one F).le hr
    have hnu : ‖(u : M)‖ = 1 := norm_one_of_norm_sub_one_lt (lt_of_lt_of_le hu hle1)
    have hsplit : ((u⁻¹ : Mˣ) : M) - 1 = -(((u : M) - 1) * ((u⁻¹ : Mˣ) : M)) := by
      rw [Units.val_inv_eq_inv_val, sub_mul, mul_inv_cancel₀ u.ne_zero, one_mul, neg_sub]
    rw [hsplit, norm_neg, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hnu, inv_one, mul_one]
    exact hu

@[simp]
theorem mem_unitGroup0_iff {u : Mˣ} : u ∈ unitGroup0 M ↔ ‖(u : M)‖ = 1 := Iff.rfl

@[simp]
theorem mem_proPUnits_iff {u : Mˣ} : u ∈ proPUnits M ↔ ‖(u : M) - 1‖ < 1 := Iff.rfl

@[simp]
theorem mem_unitFiltrationPlus_iff {r : ℝ} (hr : 0 ≤ r) {u : Mˣ} :
    u ∈ unitFiltrationPlus F M r hr ↔ ‖(u : M) - 1‖ < unifNorm F ^ r := Iff.rfl

theorem unitFiltrationPlus_zero_eq_proPUnits :
    unitFiltrationPlus F M 0 le_rfl = proPUnits M := by
  ext u
  simp

omit [FiniteDimensional ℚ_[p] F] in
theorem finset_prod_one_add_approx {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Qpbar p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∏ i ∈ s, (1 + f i) - 1‖ ≤ c ∧
      ‖∑ i ∈ s, f i‖ ≤ c ∧
      ‖∏ i ∈ s, (1 + f i) - (1 + ∑ i ∈ s, f i)‖ ≤ c ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · simpa using hc0
    · simpa using hc0
    · simpa using sq_nonneg c
  | @insert a s ha ih =>
    obtain ⟨hP, hS, hPS⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfa : ‖f a‖ ≤ c := hf a (Finset.mem_insert_self a s)
    have hfa1 : ‖1 + f a‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max 1 (f a)).trans (by rw [norm_one]; exact max_le le_rfl (hfa.trans hc1))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 =
          (1 + f a) * (∏ i ∈ s, (1 + f i) - 1) + f a := by ring
      rw [h1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hfa)
      calc
        ‖(1 + f a) * (∏ i ∈ s, (1 + f i) - 1)‖ = ‖1 + f a‖ * ‖∏ i ∈ s, (1 + f i) - 1‖ := norm_mul _ _
        _ ≤ 1 * c := mul_le_mul hfa1 hP (norm_nonneg _) zero_le_one
        _ = c := one_mul c
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hfa hS)
    · have h2 : (1 + f a) * (∏ i ∈ s, (1 + f i)) - (1 + (f a + ∑ i ∈ s, f i)) =
          (1 + f a) * (∏ i ∈ s, (1 + f i) - (1 + ∑ i ∈ s, f i)) + f a * (∑ i ∈ s, f i) := by ring
      rw [h2]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · calc
          ‖(1 + f a) * (∏ i ∈ s, (1 + f i) - (1 + ∑ i ∈ s, f i))‖
            = ‖1 + f a‖ * ‖∏ i ∈ s, (1 + f i) - (1 + ∑ i ∈ s, f i)‖ := norm_mul _ _
          _ ≤ 1 * c ^ 2 := mul_le_mul hfa1 hPS (norm_nonneg _) zero_le_one
          _ = c ^ 2 := one_mul _
      · rw [norm_mul, sq]
        exact mul_le_mul hfa hS (norm_nonneg _) hc0

omit [FiniteDimensional ℚ_[p] F] in
theorem norm_trace_le_of_le {K L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L] (hKL : K ≤ L) (x : L) :
    let _ := inclusionAlgebra hKL
    ‖Algebra.trace K L x‖ ≤ ‖x‖ := by
  dsimp only
  let _ := inclusionAlgebra hKL
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ_[p] K L
  have : CharZero K := charZero p K
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_integral K L
  have : IsScalarTower K L (Qpbar p) := inclusionAlgebra_tower hKL
  have hemb : algebraMap K (Qpbar p) (Algebra.trace K L x) =
      ∑ σ : L →ₐ[K] Qpbar p, σ x :=
    trace_eq_sum_embeddings (Qpbar p)
  rw [← norm_algebraMap' (Qpbar p) (Algebra.trace K L x), hemb]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun σ _ => by
    rw [norm_algHom_of_isAlgebraic σ (Algebra.IsAlgebraic.isAlgebraic x)]

omit [FiniteDimensional ℚ_[p] F] in
theorem norm_algebraNorm_one_add_approx {K L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L] (hKL : K ≤ L)
    (y : L) (hy1 : ‖y‖ ≤ 1) :
    let _ := inclusionAlgebra hKL
    ‖Algebra.norm K (1 + y) - 1‖ ≤ ‖y‖ ∧
      ‖Algebra.norm K (1 + y) - (1 + Algebra.trace K L y)‖ ≤ ‖y‖ ^ 2 := by
  dsimp only
  let _ := inclusionAlgebra hKL
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ_[p] K L
  have : CharZero K := charZero p K
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_integral K L
  have : IsScalarTower K L (Qpbar p) := inclusionAlgebra_tower hKL
  have hnorm_emb : algebraMap K (Qpbar p) (Algebra.norm K (1 + y)) =
      ∏ σ : L →ₐ[K] Qpbar p, (1 + σ y) := by
    rw [Algebra.norm_eq_prod_embeddings K (Qpbar p) (1 + y)]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_add, map_one]
  have htr_emb : algebraMap K (Qpbar p) (Algebra.trace K L y) =
      ∑ σ : L →ₐ[K] Qpbar p, σ y :=
    trace_eq_sum_embeddings (Qpbar p)
  have hbd := finset_prod_one_add_approx (Finset.univ : Finset (L →ₐ[K] Qpbar p))
    (fun σ => σ y) (norm_nonneg y) hy1 fun σ _ => by
      rw [norm_algHom_of_isAlgebraic σ (Algebra.IsAlgebraic.isAlgebraic y)]
  refine ⟨?_, ?_⟩
  · rw [← norm_algebraMap' (Qpbar p) (Algebra.norm K (1 + y) - 1),
      RingHom.map_sub, RingHom.map_one, hnorm_emb]
    exact hbd.1
  · rw [← norm_algebraMap' (Qpbar p) (Algebra.norm K (1 + y) - (1 + Algebra.trace K L y)),
      RingHom.map_sub, RingHom.map_add, RingHom.map_one, hnorm_emb, htr_emb]
    exact hbd.2.2

theorem norm_map_mem_unitFiltrationPlus {K L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L] (hKL : K ≤ L)
    {r : ℝ} (hr : 0 ≤ r) {u : Lˣ} (hu : u ∈ unitFiltrationPlus F L r hr) :
    let _ := inclusionAlgebra hKL
    Units.map (Algebra.norm K (S := L)) u ∈ unitFiltrationPlus F K r hr := by
  dsimp only
  let _ := inclusionAlgebra hKL
  rw [mem_unitFiltrationPlus_iff] at hu ⊢
  have hle1 : unifNorm F ^ r ≤ 1 :=
    Real.rpow_le_one (unifNorm_pos F).le (unifNorm_lt_one F).le hr
  have hy : (u : L) = 1 + ((u : L) - 1) := by ring
  have h1 := (norm_algebraNorm_one_add_approx hKL ((u : L) - 1) (hu.le.trans hle1)).1
  have hval : ((Units.map (Algebra.norm K (S := L)) u : Kˣ) : K) = Algebra.norm K (u : L) := rfl
  rw [hval, hy]
  exact lt_of_le_of_lt h1 hu

end Filtrations

/-! ### 4. Teichmüller subgroup and multiplicative unit splitting -/

section Teichmuller

variable (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]

/-- Subgroup `μ'_M ≤ Mˣ` of roots of unity of order prime to `p`. -/
def teichmullerSubgroup : Subgroup Mˣ where
  carrier := { u : Mˣ | ∃ n : ℕ, ¬ p ∣ n ∧ u ^ n = 1 }
  one_mem' := ⟨1, (Fact.out : p.Prime).not_dvd_one, one_pow 1⟩
  mul_mem' {u v} := by
    rintro ⟨n, hn, hun⟩ ⟨m, hm, hvm⟩
    refine ⟨n * m, fun hd => ((Fact.out : p.Prime).dvd_mul.mp hd).elim hn hm, ?_⟩
    rw [mul_pow, pow_mul, hun, one_pow, mul_comm n m, pow_mul, hvm, one_pow, mul_one]
  inv_mem' {u} := by
    rintro ⟨n, hn, hun⟩
    exact ⟨n, hn, by rw [inv_pow, hun, inv_one]⟩

omit [FiniteDimensional ℚ_[p] M] in
theorem norm_mem_teichmullerSubgroup {u : Mˣ} (hu : u ∈ teichmullerSubgroup M) :
    ‖(u : M)‖ = 1 := by
  obtain ⟨n, hn, hun⟩ := hu
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  have hu_pow : (u : M) ^ n = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hun
  exact norm_one_of_pow_one hu_pow hn0

/-- Lift from `unitGroup0 M` to `(integers M)ˣ`. -/
def unitGroup0EquivIntUnits : unitGroup0 M ≃* (integers M)ˣ where
  toFun u :=
    { val := ⟨(u.1 : M), u.2.le⟩
      inv := ⟨((u.1⁻¹ : Mˣ) : M), (unitGroup0 M).inv_mem u.2 |>.le⟩
      val_inv := Subtype.ext (Units.mul_inv u.1)
      inv_val := Subtype.ext (Units.inv_mul u.1) }
  invFun v :=
    ⟨{ val := (v.1 : M)
       inv := (v.inv : M)
       val_inv := congrArg Subtype.val v.val_inv
       inv_val := congrArg Subtype.val v.inv_val },
     norm_coe_unit v⟩
  left_inv u := by ext; rfl
  right_inv v := by ext; rfl
  map_mul' u v := by ext; rfl

/-- Canonical homomorphism `unitGroup0 M →* (res M)ˣ`. -/
def unitGroup0ToResUnits : unitGroup0 M →* (res M)ˣ :=
  (Units.map (residue (integers M)).toMonoidHom).comp
    (unitGroup0EquivIntUnits M).toMonoidHom

omit [FiniteDimensional ℚ_[p] M] in
theorem ker_unitGroup0ToResUnits (u : unitGroup0 M) :
    u ∈ (unitGroup0ToResUnits M).ker ↔ (u : Mˣ) ∈ proPUnits M := by
  rw [MonoidHom.mem_ker, Units.ext_iff]
  change residue (integers M) ⟨(u.1 : M), u.2.le⟩ = residue (integers M) 1 ↔ ‖(u.1 : M) - 1‖ < 1
  exact residue_eq_iff_norm

/-- Inclusion `teichmullerSubgroup M →* unitGroup0 M`. -/
def teichToUnitGroup0 : teichmullerSubgroup M →* unitGroup0 M where
  toFun ζ := ⟨ζ.1, norm_mem_teichmullerSubgroup M ζ.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem teichToResUnits_bijective :
    Function.Bijective ((unitGroup0ToResUnits M).comp (teichToUnitGroup0 M)) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro ζ hζ
    have hpro : ((teichToUnitGroup0 M ζ : unitGroup0 M) : Mˣ) ∈ proPUnits M :=
      (ker_unitGroup0ToResUnits M (teichToUnitGroup0 M ζ)).mp hζ
    have hlt : ‖(ζ.1 : M) - 1‖ < 1 := hpro
    obtain ⟨n, hn, hpow⟩ := ζ.2
    have hpow_val : (ζ.1 : M) ^ n = 1 :=
      (Units.val_pow_eq_pow_val ζ.1 n).symm.trans (congrArg Units.val hpow)
    have hval : (ζ.1 : M) = 1 := eq_of_pow_eq_one hn hpow_val (one_pow n) hlt
    exact Subtype.ext (Units.ext hval)
  · intro a
    obtain ⟨n, y, hn, hyn, hyres⟩ := exists_teich_res p a.ne_zero
    have hy_unit : IsUnit y := IsUnit.of_pow_eq_one hyn (by rintro rfl; exact hn (dvd_zero p))
    let u0 : unitGroup0 M := (unitGroup0EquivIntUnits M).symm hy_unit.unit
    have hu0_val : (u0.1 : M) = (y : M) := rfl
    have hu0_pow : (u0.1 : Mˣ) ^ n = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, hu0_val]
      exact congrArg Subtype.val hyn
    let ζ : teichmullerSubgroup M := ⟨u0.1, n, hn, hu0_pow⟩
    exact ⟨ζ, Units.ext hyres⟩

/-- Canonical isomorphism `teichmullerSubgroup M ≃* (res M)ˣ`. -/
def teichResEquiv : teichmullerSubgroup M ≃* (res M)ˣ :=
  MulEquiv.ofBijective ((unitGroup0ToResUnits M).comp (teichToUnitGroup0 M))
    (teichToResUnits_bijective M)

@[simp]
theorem teichResEquiv_apply_val (ζ : teichmullerSubgroup M) :
    ((teichResEquiv M ζ : (res M)ˣ) : res M) =
      residue (integers M) ⟨(ζ.1 : M), (norm_mem_teichmullerSubgroup M ζ.2).le⟩ := rfl

omit [Fact (Nat.Prime p)] in
private theorem comm_group_split_cancel {α : Type*} [CommGroup α] (a b x : α) :
    a * b * ((x * a⁻¹) * b⁻¹) = x := by
  calc
    a * b * ((x * a⁻¹) * b⁻¹) = (b * (b⁻¹ * (a * (a⁻¹ * x)))) := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = x := by rw [mul_inv_cancel_left, mul_inv_cancel_left]

omit [Fact (Nat.Prime p)] in
private theorem comm_group_mul_three {α : Type*} [CommGroup α] (a₁ a₂ b₁ b₂ c₁ c₂ : α) :
    a₁ * a₂ * (b₁ * b₂) * (c₁ * c₂) = (a₁ * b₁ * c₁) * (a₂ * b₂ * c₂) := by
  simp only [mul_left_comm, mul_comm]

/-- Homomorphism `(Multiplicative ℤ × μ'_M × U_M^{0+}) →* Mˣ` given by `(n, ζ, v) ↦ π^n * ζ * v`. -/
def splitUnitsHom (π : Mˣ) :
    (Multiplicative ℤ × teichmullerSubgroup M × proPUnits M) →* Mˣ where
  toFun t := π ^ t.1.toAdd * (t.2.1 : Mˣ) * (t.2.2 : Mˣ)
  map_one' := by simp
  map_mul' s t := by
    rw [Prod.fst_mul, Prod.snd_mul, Prod.fst_mul, Prod.snd_mul,
      toAdd_mul, zpow_add, Subgroup.coe_mul, Subgroup.coe_mul]
    exact comm_group_mul_three _ _ _ _ _ _

theorem splitUnitsHom_bijective (π : Mˣ) (hπ : ordInt M π = 1) :
    Function.Bijective (splitUnitsHom M π) := by
  constructor
  · rw [injective_iff_map_eq_one]
    rintro ⟨a, ζ, v⟩ h
    change π ^ a.toAdd * (ζ.1 : Mˣ) * (v.1 : Mˣ) = 1 at h
    have hv_norm : ‖(v.1 : M)‖ = 1 := norm_one_of_norm_sub_one_lt v.2
    have hζ_norm : ‖(ζ.1 : M)‖ = 1 := norm_mem_teichmullerSubgroup M ζ.2
    have ha0 : a.toAdd = 0 := by
      have hord := congrArg (ordInt M) h
      rw [ordInt_mul, ordInt_mul, ordInt_zpow, hπ, mul_one,
        (ordInt_eq_zero_iff M ζ.1).mpr hζ_norm,
        (ordInt_eq_zero_iff M v.1).mpr hv_norm,
        add_zero, add_zero, show ordInt M 1 = 0 from (ordInt_eq_zero_iff M 1).mpr (by simp)] at hord
      exact hord
    have ha1 : a = 1 := Multiplicative.toAdd.injective ha0
    rw [ha0, zpow_zero, one_mul] at h
    have hζv : (ζ.1 : Mˣ) = (v.1 : Mˣ)⁻¹ := eq_inv_of_mul_eq_one_left h
    have hv_inv_mem : (v.1 : Mˣ)⁻¹ ∈ proPUnits M := (proPUnits M).inv_mem v.2
    have hζ_in_proP : (ζ.1 : Mˣ) ∈ proPUnits M := hζv.symm ▸ hv_inv_mem
    have hζ_ker : teichToUnitGroup0 M ζ ∈ (unitGroup0ToResUnits M).ker :=
      (ker_unitGroup0ToResUnits M (teichToUnitGroup0 M ζ)).mpr hζ_in_proP
    have hζ1 : ζ = 1 := (teichResEquiv M).injective (by
      change unitGroup0ToResUnits M (teichToUnitGroup0 M ζ) = 1
      exact hζ_ker)
    subst hζ1
    simp only [OneMemClass.coe_one, one_mul] at h
    have hv1 : v = 1 := Subtype.ext h
    subst hv1
    exact Prod.ext ha1 rfl
  · intro x
    let n : ℤ := ordInt M x
    let u : Mˣ := x * (π ^ n)⁻¹
    have hu0 : u ∈ unitGroup0 M := by
      rw [mem_unitGroup0_iff, ← ordInt_eq_zero_iff]
      change ordInt M (x * (π ^ n)⁻¹) = 0
      rw [ordInt_mul, ordInt_inv, ordInt_zpow, hπ, mul_one, add_neg_cancel]
    let ζ : teichmullerSubgroup M := (teichResEquiv M).symm (unitGroup0ToResUnits M ⟨u, hu0⟩)
    let v_u : Mˣ := u * (ζ.1 : Mˣ)⁻¹
    have hv_proP : v_u ∈ proPUnits M := by
      have hv0 : v_u ∈ unitGroup0 M :=
        (unitGroup0 M).mul_mem hu0 ((unitGroup0 M).inv_mem (norm_mem_teichmullerSubgroup M ζ.2))
      rw [← ker_unitGroup0ToResUnits M ⟨v_u, hv0⟩]
      have heq : (⟨v_u, hv0⟩ : unitGroup0 M) = ⟨u, hu0⟩ * (teichToUnitGroup0 M ζ)⁻¹ := by
        ext; rfl
      rw [MonoidHom.mem_ker, heq, map_mul, map_inv]
      have hζ_map : unitGroup0ToResUnits M (teichToUnitGroup0 M ζ) =
          unitGroup0ToResUnits M ⟨u, hu0⟩ :=
        (teichResEquiv M).apply_symm_apply _
      rw [hζ_map, mul_inv_cancel]
    refine ⟨(Multiplicative.ofAdd n, ζ, ⟨v_u, hv_proP⟩), ?_⟩
    exact comm_group_split_cancel (π ^ n) (ζ.1 : Mˣ) x

/-- Canonical multiplicative splitting `Multiplicative ℤ × μ'_M × U_M^{0+} ≃* Mˣ` for any
uniformizer `π : Mˣ` with `ordInt M π = 1`. -/
def splitUnitsEquiv (π : Mˣ) (hπ : ordInt M π = 1) :
    (Multiplicative ℤ × teichmullerSubgroup M × proPUnits M) ≃* Mˣ :=
  MulEquiv.ofBijective (splitUnitsHom M π) (splitUnitsHom_bijective M π hπ)

end Teichmuller

/-! ### 5. Level-one additive characters and tame trace preservation -/

section AdditiveCharacter

/-- `ψ : AddChar M ℂ` has level one (`[AS26, §2, p. 7]`): trivial on `𝒫_M^1 = {‖x‖ < 1}` and
non-trivial on `𝒪_M = {‖x‖ ≤ 1}`. -/
def IsLevelOneChar (M : IntermediateField ℚ_[p] (Qpbar p)) (ψ : AddChar M ℂ) : Prop :=
  (∀ x : M, ‖x‖ < 1 → ψ x = 1) ∧ (∃ x : M, ‖x‖ ≤ 1 ∧ ψ x ≠ 1)

/-- Phase `exp(2πi * z.val / p^n)` on `ZMod (p^n)`. -/
def zmodPhase (n : ℕ) (z : ZMod (p ^ n)) : ℂ :=
  Complex.exp ((2 * Real.pi * ((z.val : ℝ) / (p : ℝ) ^ n) : ℝ) * Complex.I)

private theorem exp_two_pi_neg_nat_mul_I (q : ℕ) :
    Complex.exp ((2 * Real.pi * -(q : ℝ) : ℝ) * Complex.I) = 1 := by
  rw [Complex.exp_eq_one_iff]
  refine ⟨-(q : ℤ), ?_⟩
  push_cast
  ring

private theorem zmodPhase_add (n : ℕ) (a b : ZMod (p ^ n)) :
    zmodPhase (p := p) n (a + b) = zmodPhase (p := p) n a * zmodPhase (p := p) n b := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  dsimp [zmodPhase]
  rw [← Complex.exp_add]
  let q : ℕ := (a.val + b.val) / p ^ n
  have hnat : (a + b).val + p ^ n * q = a.val + b.val := by
    rw [ZMod.val_add, add_comm]
    exact Nat.div_add_mod (a.val + b.val) (p ^ n)
  have hmod : ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) - (q : ℝ) * (p : ℝ) ^ n := by
    have hc := congrArg (fun m : ℕ => (m : ℝ)) hnat
    push_cast at hc
    linarith
  have hexp :
      ((2 * Real.pi * (((a + b).val : ℝ) / (p : ℝ) ^ n) : ℝ) * Complex.I) =
        (((2 * Real.pi * ((a.val : ℝ) / (p : ℝ) ^ n) : ℝ) * Complex.I) +
          ((2 * Real.pi * ((b.val : ℝ) / (p : ℝ) ^ n) : ℝ) * Complex.I)) +
          ((2 * Real.pi * -(q : ℝ) : ℝ) * Complex.I) := by
    rw [hmod]
    have hreal : ((a.val : ℝ) + (b.val : ℝ) - (q : ℝ) * (p : ℝ) ^ n) / (p : ℝ) ^ n =
        (a.val : ℝ) / (p : ℝ) ^ n + (b.val : ℝ) / (p : ℝ) ^ n - (q : ℝ) := by
      field_simp [hp_pos.ne']
    rw [hreal]
    push_cast
    ring
  rw [hexp, Complex.exp_add, exp_two_pi_neg_nat_mul_I q, mul_one]

private theorem zmodPhase_step (n : ℕ) (y : ℤ_[p]) :
    zmodPhase (p := p) (n + 1) (PadicInt.toZModPow (n + 1) ((p : ℤ_[p]) * y)) =
      zmodPhase (p := p) n (PadicInt.toZModPow n y) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (Fact.out : p.Prime).ne_zero⟩
  let z1 := PadicInt.toZModPow (n + 1) y
  have hcast : PadicInt.toZModPow n y = ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) _ z1 := by
    have hcomp := PadicInt.zmod_cast_comp_toZModPow (p := p) n (n + 1) (Nat.le_succ n)
    exact (RingHom.congr_fun hcomp y).symm
  obtain ⟨q, hq⟩ : ∃ q : ℕ, z1.val = q * p ^ n + (PadicInt.toZModPow n y).val := by
    have hz : PadicInt.toZModPow n y = (z1.val : ZMod (p ^ n)) := by
      rw [hcast, ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [hz, ZMod.val_natCast]
    refine ⟨z1.val / p ^ n, ?_⟩
    have hd := (Nat.div_add_mod z1.val (p ^ n)).symm
    linarith [mul_comm (p ^ n) (z1.val / p ^ n)]
  have hmul : PadicInt.toZModPow (n + 1) ((p : ℤ_[p]) * y) =
      ((p * (PadicInt.toZModPow n y).val : ℕ) : ZMod (p ^ (n + 1))) := by
    rw [map_mul, map_natCast]
    change (p : ZMod (p ^ (n + 1))) * z1 = _
    rw [← ZMod.natCast_zmod_val z1, hq]
    have hzero : ((p * (q * p ^ n) : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
      have hdvd : p ^ (n + 1) ∣ p * (q * p ^ n) := ⟨q, by ring⟩
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hexp : (p : ZMod (p ^ (n + 1))) * (((q * p ^ n + (PadicInt.toZModPow n y).val : ℕ) :
        ZMod (p ^ (n + 1)))) =
        ((p * (q * p ^ n) : ℕ) : ZMod (p ^ (n + 1))) +
          ((p * (PadicInt.toZModPow n y).val : ℕ) : ZMod (p ^ (n + 1))) := by
      push_cast
      ring
    rw [hexp, hzero, zero_add]
  have hlt : p * (PadicInt.toZModPow n y).val < p ^ (n + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (PadicInt.toZModPow n y).val_lt (Fact.out : p.Prime).pos
  dsimp [zmodPhase]
  rw [hmul, ZMod.val_natCast_of_lt hlt, Nat.cast_mul, pow_succ']
  have hdiv_eq : ((p : ℝ) * ((PadicInt.toZModPow n y).val : ℝ)) / ((p : ℝ) * (p : ℝ) ^ n) =
      ((PadicInt.toZModPow n y).val : ℝ) / (p : ℝ) ^ n :=
    mul_div_mul_left _ _ hp_pos.ne'
  rw [hdiv_eq]

private theorem zmodPhase_add_steps (m : ℕ) : ∀ (k : ℕ) (y : ℤ_[p]),
    zmodPhase (p := p) (m + k) (PadicInt.toZModPow (m + k) ((p : ℤ_[p]) ^ k * y)) =
      zmodPhase (p := p) m (PadicInt.toZModPow m y) := by
  intro k
  induction k with
  | zero =>
    intro y
    simp
  | succ k ih =>
    intro y
    have hpow : (p : ℤ_[p]) ^ (k + 1) * y = (p : ℤ_[p]) * ((p : ℤ_[p]) ^ k * y) := by ring
    rw [Nat.add_succ, hpow, zmodPhase_step (m + k), ih]

theorem exists_pow_p_mul_mem_zp (x : ℚ_[p]) :
    ∃ n : ℕ, ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hx))
      (Padic.norm_p_lt_one (p := p))
    refine ⟨n, ?_⟩
    rw [norm_mul, norm_pow]
    calc
      ‖(p : ℚ_[p])‖ ^ n * ‖x‖ ≤ (‖x‖)⁻¹ * ‖x‖ :=
        mul_le_mul_of_nonneg_right hn.le (norm_nonneg x)
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

/-- Pack `p^m * x` as an element of `ℤ_[p]`. -/
def mkZpScaled (x : ℚ_[p]) (m : ℕ) (hm : ‖(p : ℚ_[p]) ^ m * x‖ ≤ 1) : ℤ_[p] :=
  ⟨(p : ℚ_[p]) ^ m * x, hm⟩

private theorem zmodPhase_indep (x : ℚ_[p]) {m n : ℕ}
    (hm : ‖(p : ℚ_[p]) ^ m * x‖ ≤ 1) (hn : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1) :
    zmodPhase (p := p) m (PadicInt.toZModPow m (mkZpScaled x m hm)) =
      zmodPhase (p := p) n (PadicInt.toZModPow n (mkZpScaled x n hn)) := by
  rcases le_total m n with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have heq : mkZpScaled x (m + k) hn = (p : ℤ_[p]) ^ k * mkZpScaled x m hm := by
      apply Subtype.ext
      change (p : ℚ_[p]) ^ (m + k) * x = (p : ℚ_[p]) ^ k * ((p : ℚ_[p]) ^ m * x)
      ring
    rw [heq, zmodPhase_add_steps m k]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have heq : mkZpScaled x (n + k) hm = (p : ℤ_[p]) ^ k * mkZpScaled x n hn := by
      apply Subtype.ext
      change (p : ℚ_[p]) ^ (n + k) * x = (p : ℚ_[p]) ^ k * ((p : ℚ_[p]) ^ n * x)
      ring
    rw [heq, zmodPhase_add_steps n k]

omit [Fact (Nat.Prime p)] in
private theorem zmodPhase_zero (z : ZMod (p ^ 0)) :
    zmodPhase (p := p) 0 z = 1 := by
  have hlt : z.val < 1 := by simpa only [pow_zero] using z.val_lt
  have hv : z.val = 0 := Nat.lt_one_iff.mp hlt
  unfold zmodPhase
  rw [hv]
  simp

/-- Standard additive character `ψ_{ℚ_p} : AddChar ℚ_[p] ℂ` trivial on `ℤ_[p]` and sending
`p⁻¹` to `exp(2πi / p)`. -/
def stdAddCharQp : AddChar ℚ_[p] ℂ where
  toFun x :=
    let n := Classical.choose (exists_pow_p_mul_mem_zp (p := p) x)
    let hn := Classical.choose_spec (exists_pow_p_mul_mem_zp (p := p) x)
    zmodPhase (p := p) n (PadicInt.toZModPow n (mkZpScaled x n hn))
  map_zero_eq_one' := by
    have h0 : ‖(p : ℚ_[p]) ^ 0 * (0 : ℚ_[p])‖ ≤ 1 := by simp
    change zmodPhase _ _ = 1
    rw [zmodPhase_indep 0 _ h0, zmodPhase_zero]
  map_add_eq_mul' x y := by
    let nx := Classical.choose (exists_pow_p_mul_mem_zp (p := p) x)
    let hnx := Classical.choose_spec (exists_pow_p_mul_mem_zp (p := p) x)
    let ny := Classical.choose (exists_pow_p_mul_mem_zp (p := p) y)
    let hny := Classical.choose_spec (exists_pow_p_mul_mem_zp (p := p) y)
    let N := max nx ny
    have hp_le1 : ‖(p : ℚ_[p])‖ ≤ 1 := (Padic.norm_p_lt_one (p := p)).le
    have hNx : ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left nx ny)
      have hN_eq : N = nx + k := hk
      have hmul : (p : ℚ_[p]) ^ N * x = (p : ℚ_[p]) ^ k * ((p : ℚ_[p]) ^ nx * x) := by
        rw [hN_eq]; ring
      rw [hmul, norm_mul, norm_pow]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hp_le1) hnx (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    have hNy : ‖(p : ℚ_[p]) ^ N * y‖ ≤ 1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_right nx ny)
      have hN_eq : N = ny + k := hk
      have hmul : (p : ℚ_[p]) ^ N * y = (p : ℚ_[p]) ^ k * ((p : ℚ_[p]) ^ ny * y) := by
        rw [hN_eq]; ring
      rw [hmul, norm_mul, norm_pow]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hp_le1) hny (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    have hNxy : ‖(p : ℚ_[p]) ^ N * (x + y)‖ ≤ 1 := by
      rw [mul_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hNx hNy)
    change zmodPhase _ _ = zmodPhase _ _ * zmodPhase _ _
    rw [zmodPhase_indep (x + y) _ hNxy, zmodPhase_indep x _ hNx, zmodPhase_indep y _ hNy]
    have hadd_zp : mkZpScaled (x + y) N hNxy = mkZpScaled x N hNx + mkZpScaled y N hNy := by
      apply Subtype.ext
      change (p : ℚ_[p]) ^ N * (x + y) = (p : ℚ_[p]) ^ N * x + (p : ℚ_[p]) ^ N * y
      ring
    rw [hadd_zp, map_add, zmodPhase_add]

theorem stdAddCharQp_apply (x : ℚ_[p]) {m : ℕ} (hm : ‖(p : ℚ_[p]) ^ m * x‖ ≤ 1) :
    stdAddCharQp (p := p) x =
      zmodPhase (p := p) m (PadicInt.toZModPow m (mkZpScaled x m hm)) :=
  zmodPhase_indep x (Classical.choose_spec (exists_pow_p_mul_mem_zp (p := p) x)) hm

theorem stdAddCharQp_eq_one_of_norm_le_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    stdAddCharQp (p := p) x = 1 := by
  have h0 : ‖(p : ℚ_[p]) ^ 0 * x‖ ≤ 1 := by simpa using hx
  rw [stdAddCharQp_apply x h0, zmodPhase_zero]

theorem stdAddCharQp_inv_p_ne_one :
    stdAddCharQp (p := p) ((p : ℚ_[p])⁻¹) ≠ 1 := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h1 : ‖(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹‖ ≤ 1 := by
    rw [pow_one, mul_inv_cancel₀ hp_ne, norm_one]
  rw [stdAddCharQp_apply ((p : ℚ_[p])⁻¹) h1]
  have hone : mkZpScaled ((p : ℚ_[p])⁻¹) 1 h1 = 1 := by
    apply Subtype.ext
    change (p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹ = 1
    rw [pow_one, mul_inv_cancel₀ hp_ne]
  have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact (Fact.out : p.Prime).one_lt⟩
  rw [hone, map_one]
  dsimp [zmodPhase]
  rw [ZMod.val_one, Nat.cast_one, pow_one]
  intro hexp
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_real : (1 : ℝ) / (p : ℝ) = (k : ℝ) := by
    have hmul : ((2 * Real.pi * (1 / (p : ℝ)) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      convert hk using 1
      push_cast
      ring
    have h1' := mul_right_cancel₀ Complex.I_ne_zero hmul
    have h2' : 2 * Real.pi * (1 / (p : ℝ)) = 2 * Real.pi * (k : ℝ) := by exact_mod_cast h1'
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2'
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
  have hlt1 : (1 : ℝ) / (p : ℝ) < 1 := div_lt_one (by linarith) |>.mpr hp_gt1
  rw [hk_real] at hpos hlt1
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hpos
  have hk1 : k < (1 : ℤ) := by exact_mod_cast hlt1
  omega

/-- Pullback of an additive character `ψ : AddChar F ℂ` along `Tr_{M/F} : M →+ F`. -/
def traceAddChar {F M : IntermediateField ℚ_[p] (Qpbar p)} (hFM : F ≤ M)
    (ψ : AddChar F ℂ) : AddChar M ℂ :=
  letI := inclusionAlgebra hFM
  ψ.compAddMonoidHom (Algebra.trace F M).toAddMonoidHom

@[simp]
theorem traceAddChar_apply {F M : IntermediateField ℚ_[p] (Qpbar p)} (hFM : F ≤ M)
    (ψ : AddChar F ℂ) (x : M) :
    let _ := inclusionAlgebra hFM
    traceAddChar hFM ψ x = ψ (Algebra.trace F M x) := rfl

theorem traceAddChar_trans {F L M : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] M]
    (hFL : F ≤ L) (hLM : L ≤ M) (ψ : AddChar F ℂ) :
    traceAddChar hLM (traceAddChar hFL ψ) = traceAddChar (hFL.trans hLM) ψ := by
  let _ := inclusionAlgebra hFL
  let _ := inclusionAlgebra hLM
  let _ := inclusionAlgebra (hFL.trans hLM)
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ_[p] F L
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite ℚ_[p] L M
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ_[p] F M
  ext x
  change ψ (Algebra.trace F L (Algebra.trace L M x)) = ψ (Algebra.trace F M x)
  rw [Algebra.trace_trace (R := F) (S := L) (T := M)]

/-- Every finite extension `F` of `ℚ_[p]` admits a level-one additive character `ψ_F`. -/
theorem exists_levelOneChar (F : IntermediateField ℚ_[p] (Qpbar p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ ψ : AddChar F ℂ, IsLevelOneChar F ψ := by
  -- Start with ψ₀(x) = stdAddCharQp (Tr_{ℚ_p}(x))
  let ψ₀ : AddChar F ℂ :=
    (stdAddCharQp (p := p)).compAddMonoidHom (Algebra.trace ℚ_[p] F).toAddMonoidHom
  -- ψ₀ is trivial on {x : F | ‖x‖ ≤ 1}
  have htr_le : ∀ x : F, ‖Algebra.trace ℚ_[p] F x‖ ≤ ‖x‖ := by
    intro x
    have : CharZero ℚ_[p] := inferInstance
    have : Algebra.IsSeparable ℚ_[p] F := Algebra.IsSeparable.of_integral ℚ_[p] F
    have hemb : algebraMap ℚ_[p] (Qpbar p) (Algebra.trace ℚ_[p] F x) =
        ∑ σ : F →ₐ[ℚ_[p]] Qpbar p, σ x :=
      trace_eq_sum_embeddings (Qpbar p)
    rw [← norm_algebraMap' (Qpbar p) (Algebra.trace ℚ_[p] F x), hemb]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun σ _ => by
      rw [norm_algHom_of_isAlgebraic σ (Algebra.IsAlgebraic.isAlgebraic x)]
  have hψ₀_int : ∀ x : F, ‖x‖ ≤ 1 → ψ₀ x = 1 := fun x hx =>
    stdAddCharQp_eq_one_of_norm_le_one ((htr_le x).trans hx)
  -- ψ₀ is non-trivial on F because Tr_{ℚ_p} : F → ℚ_p is surjective
  obtain ⟨x_nt, hx_nt⟩ : ∃ x : F, Algebra.trace ℚ_[p] F x = (p : ℚ_[p])⁻¹ := by
    have : Algebra.IsSeparable ℚ_[p] F := Algebra.IsSeparable.of_integral ℚ_[p] F
    exact Algebra.trace_surjective ℚ_[p] F ((p : ℚ_[p])⁻¹)
  have hψ₀_ne : ψ₀ x_nt ≠ 1 := by
    change stdAddCharQp (Algebra.trace ℚ_[p] F x_nt) ≠ 1
    rw [hx_nt]
    exact stdAddCharQp_inv_p_ne_one
  have hx_nt_ne : x_nt ≠ 0 := by
    rintro rfl
    simp [AddChar.map_zero_eq_one] at hψ₀_ne
  -- Find minimal k : ℕ such that ψ₀ is non-trivial on ϖ_F^(-k) * 𝒪_F
  let P (k : ℕ) : Prop := ∃ y : F, ‖y‖ ≤ 1 ∧ ψ₀ (((unifUnit F : F) ^ (-(k : ℤ))) * y) ≠ 1
  have hex_P : ∃ k : ℕ, P k := by
    let uX : Fˣ := Units.mk0 x_nt hx_nt_ne
    have hneg : ordInt F uX < 0 := by
      by_contra! hge
      exact hψ₀_ne (hψ₀_int x_nt ((ordInt_nonneg_iff F uX).mp hge))
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ordInt F uX = -(k : ℤ) :=
      ⟨(-ordInt F uX).toNat, by omega⟩
    refine ⟨k, x_nt * (unifUnit F : F) ^ (k : ℤ), ?_, ?_⟩
    · rw [norm_mul, show ‖x_nt‖ = unifNorm F ^ ordInt F uX from norm_eq_unifNorm_zpow F uX,
        hk, norm_zpow, norm_val_unifUnit, ← zpow_add₀ (unifNorm_ne_zero F), neg_add_cancel,
        zpow_zero]
    · have hmul : ((unifUnit F : F) ^ (-(k : ℤ))) * (x_nt * (unifUnit F : F) ^ (k : ℤ)) = x_nt := by
        rw [mul_comm x_nt, ← mul_assoc, ← zpow_add₀ (unifUnit F).ne_zero, neg_add_cancel,
          zpow_zero, one_mul]
      rw [hmul]
      exact hψ₀_ne
  let k₀ := Nat.find hex_P
  have hk₀_spec : P k₀ := Nat.find_spec hex_P
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0] at hk₀_spec
    obtain ⟨y, hy, hne⟩ := hk₀_spec
    simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul] at hne
    exact hne (hψ₀_int y hy)
  let c_shift : F := (unifUnit F : F) ^ (-(k₀ : ℤ))
  refine ⟨{ toFun := fun x => ψ₀ (c_shift * x)
            map_zero_eq_one' := by simp [AddChar.map_zero_eq_one]
            map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] },
    ?_, hk₀_spec⟩
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0, AddChar.map_zero_eq_one]
  · let uX : Fˣ := Units.mk0 x hx0
    have hord_ge1 : (1 : ℤ) ≤ ordInt F uX := by
      have := (ordInt_pos_iff F uX).mpr hx
      omega
    have hk_pred_lt : k₀ - 1 < k₀ := Nat.sub_lt hk₀_pos zero_lt_one
    have hnotP := Nat.find_min hex_P hk_pred_lt
    let y : F := ((unifUnit F : F) ^ (-1 : ℤ)) * x
    have hy_norm : ‖y‖ ≤ 1 := by
      change ‖((unifUnit F : F) ^ (-1 : ℤ)) * x‖ ≤ 1
      rw [norm_mul, norm_zpow, norm_val_unifUnit,
        show ‖x‖ = unifNorm F ^ ordInt F uX from norm_eq_unifNorm_zpow F uX,
        ← zpow_add₀ (unifNorm_ne_zero F), ← zpow_zero (unifNorm F), zpow_unifNorm_anti_iff]
      omega
    have hshift_eq : c_shift * x = ((unifUnit F : F) ^ (-((k₀ - 1 : ℕ) : ℤ))) * y := by
      change ((unifUnit F : F) ^ (-(k₀ : ℤ))) * x =
        ((unifUnit F : F) ^ (-((k₀ - 1 : ℕ) : ℤ))) * (((unifUnit F : F) ^ (-1 : ℤ)) * x)
      rw [← mul_assoc, ← zpow_add₀ (unifUnit F).ne_zero]
      congr 2
      omega
    change ψ₀ (c_shift * x) = 1
    rw [hshift_eq]
    by_contra hne
    exact hnotP ⟨y, hy_norm, hne⟩

/-- Extend any `K`-algebra embedding `σ : L →ₐ[K] Ω` into an algebraically closed algebraic
closure `Ω / K` to an automorphism `φ : Ω ≃ₐ[K] Ω` sending a reference embedding `ι : L →ₐ[K] Ω`
to `σ` (`∀ y : L, φ (ι y) = σ y`). -/
private theorem exists_algEquiv_comp_eq
    (K L Ω : Type*) [Field K] [Field L] [Field Ω] [IsAlgClosed Ω]
    [Algebra K L] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (ι σ : L →ₐ[K] Ω) :
    ∃ φ : Ω ≃ₐ[K] Ω, ∀ y : L, φ (ι y) = σ y := by
  let S := (⊤ : IntermediateField K Ω)
  let eS : S ≃ₐ[K] Ω := IntermediateField.topEquiv
  let ιS : L →ₐ[K] S := eS.symm.toAlgHom.comp ι
  let _ : Algebra L S := ιS.toRingHom.toAlgebra
  let _ : Algebra L Ω := σ.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K S := ⟨fun x => by
    obtain ⟨f, hf0, hfx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (eS x)
    refine ⟨f, hf0, eS.injective ?_⟩
    rw [map_zero]
    change eS.toAlgHom (Polynomial.aeval x f) = 0
    rw [← Polynomial.aeval_algHom_apply eS.toAlgHom x f]
    exact hfx⟩
  have : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq' ιS.comp_algebraMap.symm
  have : Algebra.IsAlgebraic L S := Algebra.IsAlgebraic.tower_top (K := K) L
  let f_lift : S →ₐ[L] Ω := IsAlgClosed.lift
  let fK : Ω →ₐ[K] Ω :=
    { f_lift.toRingHom.comp eS.symm.toRingHom with
      commutes' := fun k => by
        change f_lift (eS.symm (algebraMap K Ω k)) = algebraMap K Ω k
        have hk : eS.symm (algebraMap K Ω k) = ιS (algebraMap K L k) := by
          rw [AlgEquiv.commutes]
          exact (ιS.commutes k).symm
        rw [hk]
        change f_lift (algebraMap L S (algebraMap K L k)) = _
        rw [f_lift.commutes]
        exact σ.commutes k }
  have hbij : Function.Bijective fK := Algebra.IsAlgebraic.algHom_bijective fK
  refine ⟨AlgEquiv.ofBijective fK hbij, fun y => ?_⟩
  change f_lift (eS.symm (ι y)) = σ y
  change f_lift (algebraMap L S y) = algebraMap L Ω y
  exact f_lift.commutes y

/-- Residue trace link: for any `F ≤ M` and `a : integers M`, the image of `Tr_{M/F}(a)` in
`res F` equals `(e(M | F) : res F) * Tr_{res M / res F}(residue a)`. -/
theorem residue_trace_eq_ramIdxRel_mul_trace_res
    {F M : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M]
    (hFM : F ≤ M) (a : integers M) :
    let _ := inclusionAlgebra hFM
    residue (integers F) ⟨Algebra.trace F M (a : M), norm_trace_le_of_le hFM (a : M) |>.trans a.2⟩ =
      (ramIdxRel hFM : res F) * Algebra.trace (res F) (res M) (residue (integers M) a) := by
  dsimp only
  let _ := inclusionAlgebra hFM
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ_[p] F M
  have : CharZero F := charZero p F
  have : Algebra.IsSeparable F M := Algebra.IsSeparable.of_integral F M
  have : Algebra.IsSeparable (res F) (res M) := inferInstance
  have : IsScalarTower F M (Qpbar p) := inclusionAlgebra_tower hFM
  have : Algebra.IsAlgebraic F (Qpbar p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) F
  have : Algebra.IsAlgebraic (res F) (res (Qpbar p)) :=
    Algebra.IsAlgebraic.tower_top (K := res ℚ_[p]) (res F)
  have hσ_mem : ∀ σ : M →ₐ[F] Qpbar p, σ (a : M) ∈ integers (Qpbar p) := fun σ => by
    rw [mem_integers, norm_algHom_of_isAlgebraic σ (Algebra.IsAlgebraic.isAlgebraic _)]
    exact a.2
  apply (algebraMap (res F) (res (Qpbar p))).injective
  have hLHS :
      algebraMap (res F) (res (Qpbar p))
        (residue (integers F) ⟨Algebra.trace F M (a : M),
          (norm_trace_le_of_le hFM (a : M)).trans a.2⟩) =
        ∑ σ : M →ₐ[F] Qpbar p, residue (integers (Qpbar p)) ⟨σ (a : M), hσ_mem σ⟩ := by
    rw [ResidueField.algebraMap_residue]
    have hval : (algebraMap (integers F) (integers (Qpbar p))
        ⟨Algebra.trace F M (a : M), (norm_trace_le_of_le hFM (a : M)).trans a.2⟩ :
          integers (Qpbar p)) =
        ∑ σ : M →ₐ[F] Qpbar p, (⟨σ (a : M), hσ_mem σ⟩ : integers (Qpbar p)) := by
      ext
      simpa using (trace_eq_sum_embeddings (K := F) (L := M) (Qpbar p) (x := (a : M)))
    rw [hval, map_sum]
  have hRHS :
      algebraMap (res F) (res (Qpbar p))
        ((ramIdxRel hFM : res F) * Algebra.trace (res F) (res M) (residue (integers M) a)) =
        (ramIdxRel hFM : res (Qpbar p)) *
          ∑ τ : res M →ₐ[res F] res (Qpbar p), τ (residue (integers M) a) := by
    rw [map_mul, map_natCast, trace_eq_sum_embeddings (K := res F) (L := res M) (res (Qpbar p))]
  rw [hLHS, hRHS]
  let proj (σ : M →ₐ[F] Qpbar p) : res M →ₐ[res F] res (Qpbar p) :=
    { mapRes σ.toRingHom (isometry_algHom σ) with
      commutes' := fun r => by
        obtain ⟨x, rfl⟩ := residue_surjective r
        change residue (integers (Qpbar p)) ⟨σ (algebraMap F M (x : F)), _⟩ =
          algebraMap (res F) (res (Qpbar p)) (residue (integers F) x)
        rw [ResidueField.algebraMap_residue]
        congr 1
        ext
        exact σ.commutes (x : F) }
  have hproj_apply : ∀ σ : M →ₐ[F] Qpbar p,
      residue (integers (Qpbar p)) ⟨σ (a : M), hσ_mem σ⟩ = proj σ (residue (integers M) a) :=
    fun _ => rfl
  simp_rw [hproj_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ => Finset.mem_univ _)]
  suffices hcard : ∀ τ : res M →ₐ[res F] res (Qpbar p),
      (Finset.univ.filter (fun σ : M →ₐ[F] Qpbar p => proj σ = τ)).card = ramIdxRel hFM by
    calc
      ∑ τ : res M →ₐ[res F] res (Qpbar p),
          ∑ σ ∈ Finset.univ.filter (fun σ => proj σ = τ), proj σ (residue (integers M) a)
        = ∑ τ : res M →ₐ[res F] res (Qpbar p),
            (Finset.univ.filter (fun σ => proj σ = τ)).card • τ (residue (integers M) a) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]),
            Finset.sum_const]
      _ = ∑ τ : res M →ₐ[res F] res (Qpbar p),
            (ramIdxRel hFM : res (Qpbar p)) * τ (residue (integers M) a) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [hcard τ, nsmul_eq_mul]
      _ = (ramIdxRel hFM : res (Qpbar p)) *
            ∑ τ : res M →ₐ[res F] res (Qpbar p), τ (residue (integers M) a) := by
          rw [Finset.mul_sum]
  have hG_trans : ∀ τ : res M →ₐ[res F] res (Qpbar p),
      ∃ σ : M →ₐ[F] Qpbar p, proj σ = τ := by
    intro τ
    obtain ⟨φF, hφF_apply⟩ :=
      exists_algEquiv_comp_eq (res F) (res M) (res (Qpbar p))
        (IsScalarTower.toAlgHom (res F) (res M) (res (Qpbar p))) τ
    let φ : ResidueGal p :=
      { φF.toRingEquiv with
        commutes' := fun c => by
          rw [IsScalarTower.algebraMap_apply (res ℚ_[p]) (res F) (res (Qpbar p)) c]
          exact φF.commutes (algebraMap (res ℚ_[p]) (res F) c) }
    have hφF : φ ∈ F.fixingSubgroup.map (residueAction p) := by
      rw [map_fixingSubgroup_residueAction F, IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨y, rfl⟩
      exact φF.commutes y
    obtain ⟨g0, hg0F, hg0φ⟩ := hφF
    let σ0 : M →ₐ[F] Qpbar p :=
      { g0.toRingEquiv.toRingHom.comp (IsScalarTower.toAlgHom F M (Qpbar p)).toRingHom with
        commutes' := fun x => (F.mem_fixingSubgroup_iff g0).mp hg0F x x.2 }
    refine ⟨σ0, AlgHom.ext fun r => ?_⟩
    obtain ⟨x, rfl⟩ := residue_surjective r
    change residue (integers (Qpbar p)) (g0 • algebraMap (integers M) (integers (Qpbar p)) x) =
      τ (residue (integers M) x)
    rw [ResidueField.residue_smul, ← residueAction_apply, hg0φ]
    change φF (residue (integers (Qpbar p)) (algebraMap (integers M) (integers (Qpbar p)) x)) = _
    rw [← ResidueField.algebraMap_residue]
    exact hφF_apply (residue (integers M) x)
  have hlift_emb : ∀ σ : M →ₐ[F] Qpbar p,
      ∃ g ∈ F.fixingSubgroup, ∀ y : M, g (y : Qpbar p) = σ y := by
    intro σ
    obtain ⟨ψF, hψF_apply⟩ :=
      exists_algEquiv_comp_eq F M (Qpbar p) (IsScalarTower.toAlgHom F M (Qpbar p)) σ
    let g : GQp p :=
      { ψF.toRingEquiv with
        commutes' := fun q => by
          change ψF (algebraMap F (Qpbar p) (algebraMap ℚ_[p] F q)) = algebraMap ℚ_[p] (Qpbar p) q
          rw [ψF.commutes]
          rfl }
    refine ⟨g, (F.mem_fixingSubgroup_iff g).mpr fun z hz => ψF.commutes ⟨z, hz⟩, hψF_apply⟩
  have hfiber_eq : ∀ τ₁ τ₂ : res M →ₐ[res F] res (Qpbar p),
      (Finset.univ.filter (fun σ : M →ₐ[F] Qpbar p => proj σ = τ₁)).card =
        (Finset.univ.filter (fun σ : M →ₐ[F] Qpbar p => proj σ = τ₂)).card := by
    intro τ₁ τ₂
    obtain ⟨σ₁, rfl⟩ := hG_trans τ₁
    obtain ⟨σ₂, rfl⟩ := hG_trans τ₂
    obtain ⟨g₁, hg₁F, hg₁⟩ := hlift_emb σ₁
    obtain ⟨g₂, hg₂F, hg₂⟩ := hlift_emb σ₂
    let g : GQp p := g₂ * g₁⁻¹
    have hgF : g ∈ F.fixingSubgroup :=
      F.fixingSubgroup.mul_mem hg₂F (F.fixingSubgroup.inv_mem hg₁F)
    let act (h : GQp p) (hh : h ∈ F.fixingSubgroup) (σ : M →ₐ[F] Qpbar p) : M →ₐ[F] Qpbar p :=
      { h.toRingEquiv.toRingHom.comp σ.toRingHom with
        commutes' := fun x => by
          change h (σ (algebraMap F M x)) = _
          rw [σ.commutes]
          exact (F.mem_fixingSubgroup_iff h).mp hh x x.2 }
    have hact_proj : ∀ (h : GQp p) (hh : h ∈ F.fixingSubgroup) (σ : M →ₐ[F] Qpbar p)
        (r : res M),
        proj (act h hh σ) r = residueAction p h (proj σ r) := by
      intro h hh σ r
      obtain ⟨x, rfl⟩ := residue_surjective r
      have hmem : σ (x : M) ∈ integers (Qpbar p) := by
        rw [mem_integers, norm_algHom_of_isAlgebraic σ (Algebra.IsAlgebraic.isAlgebraic _)]
        exact x.2
      change residue (integers (Qpbar p)) (h • (⟨σ (x : M), hmem⟩ : integers (Qpbar p))) =
        residueAction p h (residue (integers (Qpbar p)) ⟨σ (x : M), hmem⟩)
      rw [ResidueField.residue_smul, ← residueAction_apply]
    have hg_σ₁ : act g hgF σ₁ = σ₂ := by
      ext y
      change g (σ₁ y) = σ₂ y
      rw [← hg₂ y, ← hg₁ y]
      change (g₂ * g₁⁻¹) • (g₁ • (y : Qpbar p)) = g₂ • (y : Qpbar p)
      rw [mul_smul, inv_smul_smul]
    refine Finset.card_bij (fun σ _ => act g hgF σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, AlgHom.ext fun r => ?_⟩
      rw [← hg_σ₁, hact_proj g hgF σ r, hact_proj g hgF σ₁ r, hσ.2]
    · intro σa _ σb _ hab
      ext y
      exact g.injective (AlgHom.congr_fun hab y)
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      have hginvF : g⁻¹ ∈ F.fixingSubgroup := F.fixingSubgroup.inv_mem hgF
      refine ⟨act g⁻¹ hginvF σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, AlgHom.ext fun r => ?_⟩,
        AlgHom.ext fun y => ?_⟩
      · have hr := AlgHom.congr_fun hσ.2 r
        rw [← hg_σ₁, hact_proj g hgF σ₁ r] at hr
        rw [hact_proj g⁻¹ hginvF σ r, hr]
        exact inv_smul_smul g (proj σ₁ r)
      · change g (g⁻¹ (σ y)) = σ y
        exact smul_inv_smul g (σ y)
  intro τ₀
  have hsum_cards :
      ∑ τ : res M →ₐ[res F] res (Qpbar p),
        (Finset.univ.filter (fun σ : M →ₐ[F] Qpbar p => proj σ = τ)).card =
        (Finset.univ : Finset (M →ₐ[F] Qpbar p)).card :=
    (Finset.card_eq_sum_card_fiberwise (f := proj) (fun _ _ => Finset.mem_univ _)).symm
  rw [Finset.sum_congr rfl (fun τ _ => hfiber_eq τ τ₀), Finset.sum_const, smul_eq_mul] at hsum_cards
  have hcard_res : (Finset.univ : Finset (res M →ₐ[res F] res (Qpbar p))).card = resDegRel hFM := by
    rw [Finset.card_univ, AlgHom.card (res F) (res M) (res (Qpbar p))]
    rfl
  have hcard_M : (Finset.univ : Finset (M →ₐ[F] Qpbar p)).card = Module.finrank F M := by
    rw [Finset.card_univ, AlgHom.card F M (Qpbar p)]
  rw [hcard_res, hcard_M, ← ramIdxRel_mul_resDegRel hFM, mul_comm (ramIdxRel hFM)] at hsum_cards
  exact Nat.eq_of_mul_eq_mul_left (resDegRel_pos hFM) hsum_cards

/-- `[AS26, §2, p. 7]`: If `ψ_F` has level one and `M / F` is tamely ramified, then
`ψ_M = ψ_F ∘ Tr_{M/F}` also has level one. -/
theorem isLevelOneChar_traceAddChar
    {F M : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M]
    (hFM : F ≤ M) (htame : IsTamelyRamified hFM)
    {ψ : AddChar F ℂ} (hψ : IsLevelOneChar F ψ) :
    IsLevelOneChar M (traceAddChar hFM ψ) := by
  let _ := inclusionAlgebra hFM
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ_[p] F M
  have : Algebra.IsSeparable (res F) (res M) := inferInstance
  refine ⟨fun x hx => hψ.1 _ ((norm_trace_le_of_le hFM x).trans_lt hx), ?_⟩
  -- Pick y_F ∈ 𝒪_F with ψ(y_F) ≠ 1, and show Tr_{M/F}(𝒪_M) contains an 𝒪_F-unit u₀, hence y_F!
  obtain ⟨yF, hyF_le, hyF_ne⟩ := hψ.2
  obtain ⟨a_res, ha_res⟩ := Algebra.trace_surjective (res F) (res M) (1 : res F)
  obtain ⟨a_int, rfl⟩ := residue_surjective a_res
  let tr_int : integers F :=
    ⟨Algebra.trace F M (a_int : M), (norm_trace_le_of_le hFM (a_int : M)).trans a_int.2⟩
  have hres_ne : residue (integers F) tr_int ≠ 0 := by
    rw [residue_trace_eq_ramIdxRel_mul_trace_res hFM a_int, ha_res, mul_one]
    have : CharP (res F) p := charP_res p F
    rwa [Ne, CharP.cast_eq_zero_iff (res F) p]
  have hu_norm : ‖Algebra.trace F M (a_int : M)‖ = 1 := by
    have hnot_lt : ¬ ‖tr_int‖ < 1 := (residue_eq_zero_iff_norm (x := tr_int)).not.mp hres_ne
    exact le_antisymm tr_int.2 (le_of_not_gt hnot_lt)
  have hu_ne : Algebra.trace F M (a_int : M) ≠ 0 :=
    norm_ne_zero_iff.mp (hu_norm.trans_ne one_ne_zero)
  let cF : F := yF * (Algebra.trace F M (a_int : M))⁻¹
  have hcF_le : ‖cF‖ ≤ 1 := by
    change ‖yF * (Algebra.trace F M (a_int : M))⁻¹‖ ≤ 1
    rw [norm_mul, norm_inv, hu_norm, inv_one, mul_one]
    exact hyF_le
  let xM : M := algebraMap F M cF * (a_int : M)
  refine ⟨xM, ?_, ?_⟩
  · change ‖algebraMap F M cF * (a_int : M)‖ ≤ 1
    rw [norm_mul, norm_algebraMap']
    exact (mul_le_mul hcF_le a_int.2 (norm_nonneg _) zero_le_one).trans (by norm_num)
  · change ψ (Algebra.trace F M xM) ≠ 1
    have hlin : Algebra.trace F M xM = yF := by
      change Algebra.trace F M (algebraMap F M cF * (a_int : M)) = yF
      rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
      exact inv_mul_cancel_right₀ hu_ne yF
    rw [hlin]
    exact hyF_ne

end AdditiveCharacter

end TruthMines.SelfDualConverseSharpness
