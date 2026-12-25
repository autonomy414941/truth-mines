module

public import TruthMines.Core.NumberTheory.Arith.Local.Unramified
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic

/-!
# Local Field Definitions for Self-Dual Local Converse Sharpness

Core definitions of uniformizers, discrete valuation `ordInt`, relative ramification index
`ramIdxRel`, relative residue degree `resDegRel`, tame ramification `IsTamelyRamified`, unit
filtrations (`unitGroup0`, `proPUnits`, `unitFiltrationPlus`), level-one additive characters
`IsLevelOneChar`, and trace pullbacks `traceAddChar`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SelfDualConverseSharpness

open TruthMines.Core.NumberTheory.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Classical Topology

variable {p : ℕ} [Fact p.Prime]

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

/-- Canonical norm `‖ϖ_M‖ ∈ (0, 1)` of any uniformizer of `M`. -/
def unifNorm : ℝ :=
  ‖((unifInt M : integers M) : M)‖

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

section Ramification

theorem abstract_finrank_eq_of_totRam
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

/-- `M / F` is tamely ramified when `p` does not divide `e(M | F)`. -/
def IsTamelyRamified {F M : IntermediateField ℚ_[p] (Qpbar p)} (hFM : F ≤ M) : Prop :=
  ¬ p ∣ ramIdxRel hFM


end Ramification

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
theorem mem_unitFiltrationPlus_iff {r : ℝ} (hr : 0 ≤ r) {u : Mˣ} :
    u ∈ unitFiltrationPlus F M r hr ↔ ‖(u : M) - 1‖ < unifNorm F ^ r := Iff.rfl

theorem unitFiltrationPlus_zero_eq_proPUnits :
    unitFiltrationPlus F M 0 le_rfl = proPUnits M := by
  ext u
  simp [proPUnits]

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

section AdditiveCharacter

/-- `ψ : AddChar M ℂ` has level one (`[AS26, §2, p. 7]`): trivial on `𝒫_M^1 = {‖x‖ < 1}` and
non-trivial on `𝒪_M = {‖x‖ ≤ 1}`. -/
def IsLevelOneChar (M : IntermediateField ℚ_[p] (Qpbar p)) (ψ : AddChar M ℂ) : Prop :=
  (∀ x : M, ‖x‖ < 1 → ψ x = 1) ∧ (∃ x : M, ‖x‖ ≤ 1 ∧ ψ x ≠ 1)

/-- Pullback of an additive character `ψ : AddChar F ℂ` along `Tr_{M/F} : M →+ F`. -/
def traceAddChar {F M : IntermediateField ℚ_[p] (Qpbar p)} (hFM : F ≤ M)
    (ψ : AddChar F ℂ) : AddChar M ℂ :=
  letI := inclusionAlgebra hFM
  ψ.compAddMonoidHom (Algebra.trace F M).toAddMonoidHom



end AdditiveCharacter

end TruthMines.Results.SelfDualConverseSharpness
