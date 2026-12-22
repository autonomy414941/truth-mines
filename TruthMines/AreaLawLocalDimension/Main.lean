module

public import TruthMines.AreaLawLocalDimension.Grouping
public import TruthMines.AreaLawLocalDimension.MiddleCut
public import TruthMines.AreaLawLocalDimension.Transport
public import TruthMines.Core.OperatorTheory.ManyBody.Detectability.WindowKernels
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum.Prime

/-!
# The one-dimensional area law is at least quadratic in the logarithm of the local dimension
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix ComplexOrder

namespace TruthMines.AreaLawLocalDimension

open Core.OperatorTheory.ManyBody.LiebRobinson
open Core.OperatorTheory.ManyBody.Detectability.Internal.WindowKernels

/-- A frustration-free nearest-neighbour chain of `m` sites, each of dimension at most `D`.  The
term on each bond is an orthogonal projection acting on the two sites of the bond.  There is a unit
vector annihilated by every term, it is the only ground state up to scalars, and for every set of
bonds the nonzero eigenvalues of the sum of the terms on these bonds are at least `γ`. -/
structure ProjectionChain (m D : ℕ) (γ : ℝ) where
  /-- The dimensions of the sites. -/
  d : Fin m → ℕ
  dim_le : ∀ t, d t ≤ D
  /-- The term on the bond between site `b` and site `b + 1`. -/
  h : Fin (m - 1) → SpinOp d
  supported : ∀ b, SupportedOn (bondSites b) (h b)
  isHermitian : ∀ b, (h b).IsHermitian
  idempotent : ∀ b, h b * h b = h b
  /-- The ground state. -/
  ground : SpinWord d → ℂ
  norm_ground : ∑ x, ‖ground x‖ ^ 2 = 1
  h_ground : ∀ b, h b *ᵥ ground = 0
  unique : ∀ ψ : SpinWord d → ℂ, (∑ b, h b) *ᵥ ψ = 0 → ∃ z : ℂ, ψ = z • ground
  gap : ∀ (S : Finset (Fin (m - 1))) (μ : ℝ) (ψ : SpinWord d → ℂ), ψ ≠ 0 →
    (∑ b ∈ S, h b) *ᵥ ψ = (μ : ℂ) • ψ → μ = 0 ∨ γ ≤ μ

/-- The entanglement entropy of the ground state between the first `k` sites and the rest. -/
noncomputable def ProjectionChain.entropy {m D : ℕ} {γ : ℝ} (C : ProjectionChain m D γ) (k : ℕ) :
    ℝ := entanglementEntropy (firstSites m k) C.norm_ground

section Construction

variable {q n : ℕ}

/-- The bond on which a projection of the chain acts. -/
def Term.bondOf (hn : 0 < n) : Term n → Fin (2 * n - 1)
  | .bond j => j
  | .left a => ⟨a, by omega⟩
  | .right b => ⟨n + b - 1, by omega⟩

theorem Term.card_bondOf_le (hn : 0 < n) (b : Fin (2 * n - 1)) :
    (Finset.univ.filter fun i => Term.bondOf hn i = b).card ≤ 3 := by
  let kind : Term n → ℕ := fun i => match i with
    | .bond _ => 0
    | .left _ => 1
    | .right _ => 2
  rw [← Finset.card_range 3]
  refine Finset.card_le_card_of_injOn kind (fun i _ => ?_) fun i hi j hj hij => ?_
  · rw [Finset.coe_range, Set.mem_Iio]
    rcases i with i | i | i <;> simp [kind]
  · rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    have h1 := congrArg Fin.val (hi.2.trans hj.2.symm)
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [Term.bondOf] at h1 <;>
      first
        | (congr 1; ext; omega)
        | exact absurd hij (by simp [kind])

variable [NeZero q]

/-- The matrix of the complement of a projection of the chain. -/
noncomputable def termMat (i : Term n) : SpinOp (dims q n) := by
  classical exact 1 - opMat word (P phase i)

theorem termMat_isHermitian (i : Term n) : (termMat (q := q) i).IsHermitian := by
  classical exact isHermitian_one_sub (isHermitian_opMat word (isProj_P phase i))

theorem termMat_mul_self (i : Term n) : termMat (q := q) i * termMat i = termMat i := by
  classical exact one_sub_mul_self (opMat_mul_self word (isProj_P phase i))

theorem termMat_posSemidef (i : Term n) : (termMat (q := q) i).PosSemidef :=
  posSemidef_of_proj (termMat_isHermitian i) (termMat_mul_self i)

theorem termMat_mulVec_eq_zero_iff (i : Term n) (v : SpinWord (dims q n) → ℂ) :
    termMat i *ᵥ v = 0 ↔ P phase i (pull word v) = pull word v := by
  classical
  rw [termMat, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm,
    ← (pull_injective word).eq_iff, pull_opMat]

theorem supportedOn_termMat (hn : 0 < n) (i : Term n) :
    SupportedOn (bondSites (Term.bondOf hn i)) (termMat (q := q) i) := by
  classical
  refine supportedOn_sub (supportedOn_one _) ?_
  rcases i with j | a | b
  · exact supportedOn_avg word _ _ fun s => supportedOn_shear j s
  · refine supportedOn_avg word _ _ fun w => supportedOn_left a _ ?_ w
    rw [bondSites, Finset.mem_insert]
    exact Or.inl rfl
  · refine supportedOn_avg word _ _ fun w => supportedOn_right b _ ?_ w
    rw [bondSites, Finset.mem_insert, Finset.mem_singleton]
    refine Or.inr (Fin.ext ?_)
    simp only [rgt, Term.bondOf]
    omega

/-- A word of the chain, used to restrict supported operators to their tensor factors. -/
noncomputable def baseWord : SpinWord (dims q n) :=
  word ⟨⟨0, 0, 0, 0, 0⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The projections assigned to a bond. -/
def termsAt (hn : 0 < n) (b : Fin (2 * n - 1)) : Finset (Term n) :=
  Finset.univ.filter fun i => Term.bondOf hn i = b

/-- The projection onto the common fixed space of the projections assigned to a bond. -/
noncomputable def bondProj (hn : 0 < n) (b : Fin (2 * n - 1)) : SpinOp (dims q n) :=
  physicalBlockAllowed (bondSites b) (fun i => baseWord i.1) (termsAt hn b) termMat
    fun i _ => termMat_posSemidef i

theorem bondProj_fixed_iff (hn : 0 < n) (b : Fin (2 * n - 1)) (v : SpinWord (dims q n) → ℂ) :
    bondProj hn b *ᵥ v = v ↔
      ∀ i, Term.bondOf hn i = b → P phase i (pull word v) = pull word v := by
  rw [bondProj, physicalBlockFixed_iff (bondSites b) _ (termsAt hn b) termMat
    (fun i hi => by
      have h := (Finset.mem_filter.mp hi).2
      exact h ▸ supportedOn_termMat hn i)
    (fun i _ => termMat_posSemidef i) (fun i _ => termMat_mul_self i) v]
  simp only [termsAt, Finset.mem_filter, Finset.mem_univ, true_and, termMat_mulVec_eq_zero_iff]

theorem isProj_bondProj (hn : 0 < n) (b : Fin (2 * n - 1)) :
    IsProj (matOp word (bondProj (q := q) hn b)) := by
  classical
  exact isProj_matOp word (physicalBlockAllowed_hermitian _ _ _ _ _)
    (physicalBlockAllowed_idempotent _ _ _ _ _)

end Construction

/-- **A chain with entropy quadratic in the logarithm of the local dimension.**  For every prime
`q` and every `n ≥ 1` there is a frustration-free chain of `2 n` sites of dimension at most
`q ^ (4 n)` whose terms are projections, with a unique ground state and gap at least
`(1 - 4 / √q) / 3` for the sum over any set of bonds, whose ground state has entanglement entropy
exactly `n ^ 2 log q` across the middle bond. -/
theorem exists_chain (q : ℕ) [Fact q.Prime] {n : ℕ} (hn : 0 < n) :
    ∃ C : ProjectionChain (2 * n) (q ^ (4 * n)) ((1 - 4 / √q) / 3),
      C.entropy n = (n : ℝ) ^ 2 * Real.log q := by
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hε : (0 : ℝ) ≤ 1 / √q := by positivity
  have hε2 : (1 / √q) ^ 2 = (q : ℝ)⁻¹ := by rw [div_pow, one_pow, Real.sq_sqrt hq.le, one_div]
  -- normalization of the ground vector
  set w : SpinWord (dims q n) → ℂ := fun x => ground phase (word.symm x) with hw
  have hpw : pull word w = ground phase := pull_symm word _
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (word ⟨⟨0, 0, 0, 0, 0⟩, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩)
    rw [hw] at h1
    simp only [Equiv.symm_apply_apply, ground_apply, Pi.zero_apply] at h1
    rw [ite_eq_left (by simp [Arr.defect])] at h1
    have h2 := AddChar.norm_apply (ZMod.stdAddChar (N := q))
      (-phase (⟨⟨0, 0, 0, 0, 0⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ : Conf q n))
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  have hnorm : 0 < ‖pull word w‖ := norm_pos_iff.mpr fun h => hw0 (pull_injective word (by simpa using h))
  set z : ℂ := ((‖pull word w‖⁻¹ : ℝ) : ℂ) with hz
  have hz0 : z ≠ 0 := by
    rw [hz]
    exact_mod_cast (inv_pos.mpr hnorm).ne'
  have hunit : ∑ x, ‖(z • w) x‖ ^ 2 = 1 := by
    rw [← norm_sq_pull word, map_smul, norm_smul, hz, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne', one_pow]
  have hker : ∀ (b : Fin (2 * n - 1)) (v : SpinWord (dims q n) → ℂ),
      (1 - bondProj hn b) *ᵥ v = 0 ↔ bondProj hn b *ᵥ v = v := by
    intro b v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  have hpull : ∀ (S : Finset (Fin (2 * n - 1))) (v : SpinWord (dims q n) → ℂ),
      pull word ((∑ b ∈ S, (1 - bondProj hn b)) *ᵥ v) =
        ∑ b ∈ S, (pull word v - matOp word (bondProj hn b) (pull word v)) := by
    intro S v
    rw [Matrix.sum_mulVec, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, matOp_pull]
  have hfix : ∀ b f, matOp word (bondProj (q := q) hn b) f = f ↔
      ∀ i, Term.bondOf hn i = b → P phase i f = f := by
    intro b f
    rw [← pull_symm word f, matOp_pull, (pull_injective word).eq_iff, bondProj_fixed_iff]
  let C : ProjectionChain (2 * n) (q ^ (4 * n)) ((1 - 4 / √q) / 3) :=
    { d := dims q n
      dim_le := dims_le
      h := fun b => 1 - bondProj hn b
      supported := fun b => supportedOn_sub (supportedOn_one _)
        (physicalBlockAllowed_supported _ _ _ _ _)
      isHermitian := fun b => isHermitian_one_sub (physicalBlockAllowed_hermitian _ _ _ _ _)
      idempotent := fun b => one_sub_mul_self (physicalBlockAllowed_idempotent _ _ _ _ _)
      ground := z • w
      norm_ground := hunit
      h_ground := fun b => by
        rw [hker, bondProj_fixed_iff]
        intro i _
        rw [map_smul, hpw, map_smul, P_ground]
      unique := fun ψ hψ => by
        have h1 := hpull Finset.univ ψ
        rw [hψ, map_zero] at h1
        have h2 : ∑ b, ‖pull word ψ - matOp word (bondProj hn b) (pull word ψ)‖ ^ 2 = 0 := by
          have h3 := congrArg (fun f => (⟪pull word ψ, f⟫_ℂ).re) h1
          simp only [inner_zero_right, Complex.zero_re, inner_sum, Complex.re_sum] at h3
          rw [h3]
          exact Finset.sum_congr rfl fun b _ => ((isProj_bondProj hn b).re_inner_sub _).symm
        have h4 : ∀ b, matOp word (bondProj hn b) (pull word ψ) = pull word ψ := by
          intro b
          have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp h2 b
            (Finset.mem_univ b)
          exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h5))).symm
        obtain ⟨y, hy⟩ := exists_eq_smul_ground phase fun i =>
          (hfix (Term.bondOf hn i) (pull word ψ)).mp (h4 _) i rfl
        refine ⟨y * z⁻¹, pull_injective word ?_⟩
        rw [map_smul, map_smul, hpw, smul_smul, inv_mul_cancel_right₀ hz0, hy]
      gap := fun S μ ψ hψ h => by
        have h1 := group_gap (isProj_P phase) (isProj_bondProj hn) (Term.bondOf hn)
          (Term.card_bondOf_le hn) hfix (γ := 1 - 4 * (1 / √q))
          (fun T f => sum_gap phase hε hε2 T f) S (μ := μ) (f := pull word ψ)
          (fun h0 => hψ (pull_injective word (by rw [h0, map_zero])))
          (by rw [← hpull, h, map_smul])
        rwa [mul_one_div] at h1 }
  exact ⟨C, entropy_ground hunit fun x => rfl⟩

/-- For every bound on the local dimension there is a chain with a larger local dimension `D`, gap
at least `1 / 4`, and entropy at least `(log D) ^ 2 / (16 log 257)`. -/
theorem exists_entropy_eq_sq {n : ℕ} (hn : 0 < n) :
    ∃ C : ProjectionChain (2 * n) (257 ^ (4 * n)) (1 / 4),
      C.entropy n = Real.log ((257 ^ (4 * n) : ℕ) : ℝ) ^ 2 / (16 * Real.log 257) := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  obtain ⟨C, hC⟩ := exists_chain 257 hn
  have hγ : (1 / 4 : ℝ) ≤ (1 - 4 / √((257 : ℕ) : ℝ)) / 3 := by
    have h1 : (16 : ℝ) < √((257 : ℕ) : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have h2 : 4 / √((257 : ℕ) : ℝ) ≤ 4 / 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1.le
    linarith
  refine ⟨{ C with gap := fun S μ ψ hψ h => (C.gap S μ ψ hψ h).imp_right hγ.trans }, ?_⟩
  refine Eq.trans hC ?_
  have hlog : Real.log 257 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  field_simp
  ring

/-- **No subquadratic dependence on the logarithm of the local dimension.**  For every `δ > 0` and
every constant `K` there is a frustration-free chain of projections with a unique ground state and
gap at least `1 / 4` for every set of bonds, whose ground state has entanglement entropy larger
than `K (log D) ^ (2 - δ)` across some cut, where `D` bounds the local dimension. -/
theorem no_subquadratic_area_law {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ (m D k : ℕ) (C : ProjectionChain m D (1 / 4)), K * Real.log D ^ (2 - δ) < C.entropy k := by
  have hc : 1 < Real.log 257 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hδ).eventually_gt_atTop (K * (16 * Real.log 257)))
  obtain ⟨n, hn⟩ := exists_nat_ge (max x₀ 1)
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := by exact_mod_cast hn1
  obtain ⟨C, hC⟩ := exists_entropy_eq_sq hn0
  refine ⟨_, _, n, C, ?_⟩
  set L := Real.log ((257 ^ (4 * n) : ℕ) : ℝ) with hL
  have hLn : (n : ℝ) ≤ L := by
    rw [hL, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith
  have hL0 : 0 < L := by linarith
  have h1 := hx₀ L (((le_max_left _ _).trans hn).trans hLn)
  have h2 : L ^ (2 - δ) * L ^ δ = L ^ 2 := by
    rw [← Real.rpow_add hL0, sub_add_cancel, ← Real.rpow_natCast]
    norm_num
  rw [hC, lt_div_iff₀ (by linarith), ← h2, mul_right_comm, mul_comm]
  exact mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hL0 _)

end TruthMines.AreaLawLocalDimension
