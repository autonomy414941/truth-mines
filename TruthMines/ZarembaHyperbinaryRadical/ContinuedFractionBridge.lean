import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.ZarembaHyperbinaryRadical.Defs

set_option autoImplicit false

/-!
# Continuant Matrix Algebra and Bridge to Mathlib's `GenContFract.of`

This module establishes the `2 × 2` integer continuant matrix model `Mat2` for finite simple
continued fractions `[0; c₁, …, cᵣ]` and connects `evalCF` and `IsCanonicalCF` directly to
Mathlib's `GenContFract.of ((a : ℚ) / (q : ℚ))` and `ZarembaBounded q M`.
-/

namespace TruthMines.ZarembaHyperbinaryRadical

/-- `2 × 2` integer matrix `[[a, b], [c, d]]` used for continuant recurrences and folding. -/
@[ext]
structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

namespace Mat2

def one : Mat2 := ⟨1, 0, 0, 1⟩

def mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def transpose (M : Mat2) : Mat2 :=
  ⟨M.a, M.c, M.b, M.d⟩

def det (M : Mat2) : ℤ :=
  M.a * M.d - M.b * M.c

@[simp] theorem one_mul (M : Mat2) : one.mul M = M := by
  ext <;> simp [one, mul]

@[simp] theorem mul_one (M : Mat2) : M.mul one = M := by
  ext <;> simp [one, mul]

theorem mul_assoc (A B C : Mat2) : (A.mul B).mul C = A.mul (B.mul C) := by
  ext <;> simp [mul] <;> ring

theorem transpose_mul (A B : Mat2) : (A.mul B).transpose = B.transpose.mul A.transpose := by
  ext <;> simp [mul, transpose] <;> ring

@[simp] theorem transpose_one : one.transpose = one := rfl

@[simp] theorem det_one : one.det = 1 := by simp [one, det]

theorem det_mul (A B : Mat2) : (A.mul B).det = A.det * B.det := by
  simp [mul, det]; ring

end Mat2

/-- Elementary partial-quotient matrix `[[k, 1], [1, 0]]`. -/
def elemMat (k : ℤ) : Mat2 := ⟨k, 1, 1, 0⟩

@[simp] theorem elemMat_transpose (k : ℤ) : (elemMat k).transpose = elemMat k := rfl

@[simp] theorem elemMat_det (k : ℤ) : (elemMat k).det = -1 := by
  simp [elemMat, Mat2.det]

/-- Continuant matrix product `elemMat c₁ · … · elemMat cᵣ` of a partial-quotient word. -/
def wordMat : List ℕ → Mat2
  | [] => Mat2.one
  | c :: cs => (elemMat (c : ℤ)).mul (wordMat cs)

@[simp] theorem wordMat_nil : wordMat [] = Mat2.one := rfl

@[simp] theorem wordMat_cons (c : ℕ) (cs : List ℕ) :
    wordMat (c :: cs) = (elemMat (c : ℤ)).mul (wordMat cs) := rfl

theorem wordMat_append (u v : List ℕ) :
    wordMat (u ++ v) = (wordMat u).mul (wordMat v) := by
  induction u with
  | nil => simp
  | cons c cs ih => simp [ih, Mat2.mul_assoc]

theorem wordMat_reverse (w : List ℕ) :
    wordMat w.reverse = (wordMat w).transpose := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    simp [wordMat_append, ih, Mat2.transpose_mul]

theorem wordMat_det (w : List ℕ) :
    (wordMat w).det = (-1 : ℤ) ^ w.length := by
  induction w with
  | nil => simp
  | cons c cs ih =>
    simp [Mat2.det_mul, ih, pow_succ, mul_comm]

/-- Continuant denominator `Q` of `[0; c₁, …, cᵣ] = P / Q`. -/
def cfDen (w : List ℕ) : ℕ := (wordMat w).a.toNat

/-- Continuant numerator `P` of `[0; c₁, …, cᵣ] = P / Q`. -/
def cfNum (w : List ℕ) : ℕ := (wordMat w).c.toNat

theorem wordMat_entries_nonneg {w : List ℕ} (hpos : ∀ c ∈ w, 1 ≤ c) :
    1 ≤ (wordMat w).a ∧ 0 ≤ (wordMat w).b ∧ 0 ≤ (wordMat w).c ∧ 0 ≤ (wordMat w).d := by
  induction w with
  | nil => simp [wordMat, Mat2.one]
  | cons c cs ih =>
    have hc1 : (1 : ℤ) ≤ (c : ℤ) := by
      exact_mod_cast hpos c (List.mem_cons_self ..)
    have ⟨ha, hb, hc, hd⟩ := ih (fun x hx => hpos x (List.mem_cons_of_mem c hx))
    simp only [wordMat_cons, elemMat, Mat2.mul, one_mul, zero_mul, add_zero]
    refine ⟨?_, ?_, by omega, hb⟩
    · nlinarith
    · nlinarith

theorem wordMat_c_pos_of_ne_nil {w : List ℕ} (hne : w ≠ []) (hpos : ∀ c ∈ w, 1 ≤ c) :
    1 ≤ (wordMat w).c := by
  cases w with
  | nil => contradiction
  | cons c cs =>
    have ⟨ha, _, _, _⟩ := wordMat_entries_nonneg (fun x hx => hpos x (List.mem_cons_of_mem c hx))
    simp only [wordMat_cons, elemMat, Mat2.mul, one_mul, zero_mul, add_zero]
    exact ha

theorem wordMat_c_lt_a_of_canonical {w : List ℕ} (hcan : IsCanonicalCF w) :
    1 ≤ (wordMat w).c ∧ (wordMat w).c < (wordMat w).a := by
  rcases hcan with ⟨hne, hpos, hlast⟩
  cases w with
  | nil => contradiction
  | cons c cs =>
    cases cs with
    | nil =>
      simp only [List.getLastD] at hlast
      have hc2 : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hlast
      simp only [wordMat_cons, wordMat_nil, Mat2.mul_one, elemMat]
      omega
    | cons c₂ cs' =>
      have hc1 : (1 : ℤ) ≤ (c : ℤ) := by
        exact_mod_cast hpos c (List.mem_cons_self ..)
      have hsub : ∀ x ∈ (c₂ :: cs'), 1 ≤ x :=
        fun x hx => hpos x (List.mem_cons_of_mem c hx)
      have ⟨ha, _, _, _⟩ := wordMat_entries_nonneg hsub
      have hc_pos : 1 ≤ (wordMat (c₂ :: cs')).c :=
        wordMat_c_pos_of_ne_nil (List.cons_ne_nil c₂ cs') hsub
      have h_step_a : (wordMat (c :: c₂ :: cs')).a =
          (c : ℤ) * (wordMat (c₂ :: cs')).a + (wordMat (c₂ :: cs')).c := by
        simp [elemMat, Mat2.mul]
      have h_step_c : (wordMat (c :: c₂ :: cs')).c = (wordMat (c₂ :: cs')).a := by
        simp [elemMat, Mat2.mul]
      rw [h_step_c, h_step_a]
      refine ⟨ha, ?_⟩
      nlinarith

theorem cfDen_coe_of_pos {w : List ℕ} (hpos : ∀ c ∈ w, 1 ≤ c) :
    ((cfDen w : ℕ) : ℤ) = (wordMat w).a := by
  have ha := (wordMat_entries_nonneg hpos).1
  unfold cfDen
  exact Int.toNat_of_nonneg (by omega)

theorem cfNum_coe_of_pos {w : List ℕ} (hpos : ∀ c ∈ w, 1 ≤ c) :
    ((cfNum w : ℕ) : ℤ) = (wordMat w).c := by
  have hc := (wordMat_entries_nonneg hpos).2.2.1
  unfold cfNum
  exact Int.toNat_of_nonneg hc

theorem cfNum_coprime_cfDen {w : List ℕ} (hpos : ∀ c ∈ w, 1 ≤ c) :
    Nat.Coprime (cfNum w) (cfDen w) := by
  refine Nat.coprime_of_dvd' fun p _ hpn hpd => ?_
  have hpc : (p : ℤ) ∣ (wordMat w).c := by
    rw [← cfNum_coe_of_pos hpos]; exact_mod_cast hpn
  have hpa : (p : ℤ) ∣ (wordMat w).a := by
    rw [← cfDen_coe_of_pos hpos]; exact_mod_cast hpd
  have hpdet : (p : ℤ) ∣ (wordMat w).det := by
    unfold Mat2.det
    exact dvd_sub (dvd_mul_of_dvd_left hpa _) (dvd_mul_of_dvd_right hpc _)
  have habs : ((wordMat w).det).natAbs = 1 := by
    rw [wordMat_det]
    simp
  have hdvd : p ∣ ((wordMat w).det).natAbs := Int.natAbs_dvd_natAbs.mpr hpdet
  rwa [habs] at hdvd

theorem evalCF_eq_rat {w : List ℕ} (hpos : ∀ c ∈ w, 1 ≤ c) :
    evalCF w = (cfNum w : ℚ) / (cfDen w : ℚ) := by
  induction w with
  | nil => simp [evalCF, cfNum, cfDen, wordMat, Mat2.one]
  | cons c cs ih =>
    have hsub : ∀ x ∈ cs, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem c hx)
    have hc1 : 1 ≤ c := hpos c (List.mem_cons_self ..)
    have ⟨ha, _, hcc, _⟩ := wordMat_entries_nonneg hsub
    have hden_cs : ((cfDen cs : ℕ) : ℚ) = ((wordMat cs).a : ℚ) := by
      exact_mod_cast cfDen_coe_of_pos hsub
    have hnum_cs : ((cfNum cs : ℕ) : ℚ) = ((wordMat cs).c : ℚ) := by
      exact_mod_cast cfNum_coe_of_pos hsub
    have hden_cons : ((cfDen (c :: cs) : ℕ) : ℚ) = (c : ℚ) * ((wordMat cs).a : ℚ) + ((wordMat cs).c : ℚ) := by
      have h1 := cfDen_coe_of_pos hpos
      have h2 : (wordMat (c :: cs)).a = (c : ℤ) * (wordMat cs).a + (wordMat cs).c := by
        simp [wordMat_cons, elemMat, Mat2.mul]
      have h3 : ((cfDen (c :: cs) : ℕ) : ℤ) = (c : ℤ) * (wordMat cs).a + (wordMat cs).c :=
        h1.trans h2
      exact_mod_cast h3
    have hnum_cons : ((cfNum (c :: cs) : ℕ) : ℚ) = ((wordMat cs).a : ℚ) := by
      have h1 := cfNum_coe_of_pos hpos
      have h2 : (wordMat (c :: cs)).c = (wordMat cs).a := by
        simp [wordMat_cons, elemMat, Mat2.mul]
      exact_mod_cast h1.trans h2
    have ha_pos : (0 : ℚ) < ((wordMat cs).a : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < (wordMat cs).a)
    have hnew_pos : (0 : ℚ) < (c : ℚ) * ((wordMat cs).a : ℚ) + ((wordMat cs).c : ℚ) := by
      have hc_q : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc1
      have hcc_q : (0 : ℚ) ≤ ((wordMat cs).c : ℚ) := by exact_mod_cast hcc
      nlinarith
    rw [evalCF, ih hsub, hnum_cs, hden_cs, hnum_cons, hden_cons]
    field_simp

theorem evalCF_pos_lt_one_of_canonical {w : List ℕ} (hcan : IsCanonicalCF w) :
    0 < evalCF w ∧ evalCF w < 1 := by
  have ⟨hc1, hca⟩ := wordMat_c_lt_a_of_canonical hcan
  rw [evalCF_eq_rat hcan.2.1]
  have hnum : ((cfNum w : ℕ) : ℚ) = ((wordMat w).c : ℚ) := by
    exact_mod_cast cfNum_coe_of_pos hcan.2.1
  have hden : ((cfDen w : ℕ) : ℚ) = ((wordMat w).a : ℚ) := by
    exact_mod_cast cfDen_coe_of_pos hcan.2.1
  rw [hnum, hden]
  have hc_pos : (0 : ℚ) < ((wordMat w).c : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < (wordMat w).c)
  have hlt : ((wordMat w).c : ℚ) < ((wordMat w).a : ℚ) := by exact_mod_cast hca
  have ha_pos : (0 : ℚ) < ((wordMat w).a : ℚ) := lt_trans hc_pos hlt
  exact ⟨div_pos hc_pos ha_pos, (div_lt_one ha_pos).mpr hlt⟩

private theorem canonical_tail {c : ℕ} {cs : List ℕ} (hcan : IsCanonicalCF (c :: cs))
    (hne : cs ≠ []) : IsCanonicalCF cs := by
  rcases hcan with ⟨_, hpos, hlast⟩
  refine ⟨hne, fun x hx => hpos x (List.mem_cons_of_mem c hx), ?_⟩
  cases cs with
  | nil => contradiction
  | cons c₂ cs' =>
    simpa [List.getLastD] using hlast

/-- Every `IntFractPair.stream` step `(n + 1)` of `evalCF w` for a canonical continued-fraction
word `w` produces an integer part `(c : ℤ)` coming from some entry `c ∈ w`. -/
theorem stream_evalCF_mem {w : List ℕ} (hcan : IsCanonicalCF w) :
    ∀ (n : ℕ) (p : GenContFract.IntFractPair ℚ),
      GenContFract.IntFractPair.stream (evalCF w) (n + 1) = some p →
        ∃ c ∈ w, p.b = (c : ℤ) := by
  induction w with
  | nil => exact absurd rfl hcan.1
  | cons c cs ih =>
    intro n p hstream
    have ⟨hv0, hv1⟩ := evalCF_pos_lt_one_of_canonical hcan
    have hfr_v : Int.fract (evalCF (c :: cs)) = evalCF (c :: cs) :=
      Int.fract_eq_self.mpr ⟨le_of_lt hv0, hv1⟩
    have hfr_ne : Int.fract (evalCF (c :: cs)) ≠ 0 := by
      rw [hfr_v]; exact ne_of_gt hv0
    rw [GenContFract.IntFractPair.stream_succ hfr_ne n, hfr_v] at hstream
    cases cs with
    | nil =>
      have hinv : (evalCF [c])⁻¹ = ((c : ℤ) : ℚ) := by
        simp [evalCF]
      rw [hinv] at hstream
      cases n with
      | zero =>
        simp only [GenContFract.IntFractPair.stream_zero, Option.some.injEq] at hstream
        refine ⟨c, List.mem_cons_self .., ?_⟩
        rw [← hstream]
        simp [GenContFract.IntFractPair.of]
      | succ m =>
        rw [GenContFract.IntFractPair.stream_succ_of_int (c : ℤ) m] at hstream
        contradiction
    | cons c₂ cs' =>
      have htail : IsCanonicalCF (c₂ :: cs') :=
        canonical_tail hcan (List.cons_ne_nil c₂ cs')
      have ⟨hu0, hu1⟩ := evalCF_pos_lt_one_of_canonical htail
      have hinv : (evalCF (c :: c₂ :: cs'))⁻¹ = ((c : ℤ) : ℚ) + evalCF (c₂ :: cs') := by
        simp [evalCF]
      rw [hinv] at hstream
      cases n with
      | zero =>
        simp only [GenContFract.IntFractPair.stream_zero, Option.some.injEq] at hstream
        refine ⟨c, List.mem_cons_self .., ?_⟩
        rw [← hstream]
        simp only [GenContFract.IntFractPair.of]
        rw [add_comm, Int.floor_add_intCast]
        have h0 : ⌊evalCF (c₂ :: cs')⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨le_of_lt hu0, hu1⟩
        omega
      | succ m =>
        have hfr_u : Int.fract (((c : ℤ) : ℚ) + evalCF (c₂ :: cs')) = evalCF (c₂ :: cs') := by
          rw [add_comm, Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨le_of_lt hu0, hu1⟩
        have hfr_u_ne : Int.fract (((c : ℤ) : ℚ) + evalCF (c₂ :: cs')) ≠ 0 := by
          rw [hfr_u]; exact ne_of_gt hu0
        rw [GenContFract.IntFractPair.stream_succ hfr_u_ne m, hfr_u] at hstream
        have hfr_tail : Int.fract (evalCF (c₂ :: cs')) = evalCF (c₂ :: cs') :=
          Int.fract_eq_self.mpr ⟨le_of_lt hu0, hu1⟩
        have hfr_tail_ne : Int.fract (evalCF (c₂ :: cs')) ≠ 0 := by
          rw [hfr_tail]; exact ne_of_gt hu0
        have hback :
            GenContFract.IntFractPair.stream (evalCF (c₂ :: cs')) (m + 1) = some p := by
          rw [GenContFract.IntFractPair.stream_succ hfr_tail_ne m, hfr_tail]
          exact hstream
        obtain ⟨x, hx, hpx⟩ := ih htail m p hback
        exact ⟨x, List.mem_cons_of_mem c hx, hpx⟩

/-- Every partial denominator of `GenContFract.of (evalCF w)` for a canonical word `w` is the
rational cast of some entry `c ∈ w`. -/
theorem partDens_evalCF_mem {w : List ℕ} (hcan : IsCanonicalCF w)
    (n : ℕ) (b : ℚ)
    (hb : (GenContFract.of (evalCF w)).partDens.get? n = some b) :
    ∃ c ∈ w, b = (c : ℚ) := by
  have hmap :
      (GenContFract.of (evalCF w)).partDens.get? n =
        (GenContFract.IntFractPair.stream (evalCF w) (n + 1)).map (fun p => (p.b : ℚ)) := by
    simp only [GenContFract.of, GenContFract.partDens, GenContFract.IntFractPair.seq1,
      Stream'.Seq.map, Stream'.Seq.get?, Stream'.Seq.tail, Stream'.map, Stream'.get, Stream'.tail,
      Option.map_map]
    rfl
  rw [hmap, Option.map_eq_some_iff] at hb
  obtain ⟨p, hp, rfl⟩ := hb
  obtain ⟨c, hcw, hpb⟩ := stream_evalCF_mem hcan n p hp
  exact ⟨c, hcw, by simp [hpb]⟩

/-- A canonical continued-fraction word `w` with continuant denominator `q` and entries `≤ M`
witnesses `ZarembaBounded q M`. -/
theorem zarembaBounded_of_canonicalCF {q M : ℕ} {w : List ℕ}
    (hcan : IsCanonicalCF w) (hden : cfDen w = q) (hbnd : ∀ c ∈ w, c ≤ M) :
    ZarembaBounded q M := by
  have ⟨hc1, hca⟩ := wordMat_c_lt_a_of_canonical hcan
  have hnum_coe := cfNum_coe_of_pos hcan.2.1
  have hden_coe := cfDen_coe_of_pos hcan.2.1
  refine ⟨cfNum w, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [← hden]; exact cfNum_coprime_cfDen hcan.2.1
  · intro n b hb
    have heval : ((cfNum w : ℚ) / (q : ℚ)) = evalCF w := by
      rw [← hden, evalCF_eq_rat hcan.2.1]
    rw [heval] at hb
    obtain ⟨c, hcw, rfl⟩ := partDens_evalCF_mem hcan n b hb
    exact_mod_cast hbnd c hcw

/-- Every foldable word in `IsFoldableCF M w` is canonical. -/
theorem IsFoldableCF.isCanonicalCF {M : ℕ} {w : List ℕ} (hf : IsFoldableCF M w) :
    IsCanonicalCF w := by
  rcases hf with ⟨hlen, hmem, _, _, hlast2, _⟩
  refine ⟨?_, fun c hc => (hmem c hc).1, hlast2⟩
  intro hnil
  subst hnil
  simp at hlen

/-- Every foldable word in `IsFoldableCF M w` with continuant denominator `q` witnesses
`ZarembaBounded q M`. -/
theorem zarembaBounded_of_foldableCF {q M : ℕ} {w : List ℕ}
    (hf : IsFoldableCF M w) (hden : cfDen w = q) :
    ZarembaBounded q M :=
  zarembaBounded_of_canonicalCF hf.isCanonicalCF hden (fun c hc => (hf.2.1 c hc).2)

/-- Monotonicity of `IsFoldableCF` in the bound `M`. -/
theorem IsFoldableCF.mono {M₁ M₂ : ℕ} {w : List ℕ} (hle : M₁ ≤ M₂) (hf : IsFoldableCF M₁ w) :
    IsFoldableCF M₂ w := by
  rcases hf with ⟨hlen, hmem, hh1, hh2, hl1, hl2⟩
  exact ⟨hlen, fun c hc => ⟨(hmem c hc).1, le_trans (hmem c hc).2 hle⟩,
    hh1, le_trans hh2 hle, hl1, le_trans hl2 hle⟩

/-- Monotonicity of `ZarembaBounded` in the bound `M`. -/
theorem ZarembaBounded.mono {q M₁ M₂ : ℕ} (hle : M₁ ≤ M₂) (hz : ZarembaBounded q M₁) :
    ZarembaBounded q M₂ := by
  rcases hz with ⟨a, ha1, haq, hcop, hbnd⟩
  refine ⟨a, ha1, haq, hcop, fun n b hb => le_trans (hbnd n b hb) ?_⟩
  exact_mod_cast hle

end TruthMines.ZarembaHyperbinaryRadical
