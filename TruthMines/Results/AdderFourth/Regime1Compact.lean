module

public import TruthMines.Results.AdderFourth.Regime1Tail

/-!
# Regime 1 Compact Verifier (`c ∈ [0, 7/4]`, `a ∈ (1, 61/50]`)

Certifies the homogeneous second-derivative inequality
`W1SecondDerivLHS v w c ≤ (1 + c²) / (1 + v.b c²)` across `c ∈ [0, 7/4]` and all `88`
parameter steps `kb ∈ {0, …, 87}` (`b ∈ (0, 11/50]`, `D = 400`).

Key ingredients:
1. Non-singular `1/b` cancellation via `log1pDivBWide` (`log(1 + b y) / b = 2 log(1 + b y / (√(1 + b y) + 1)) / b`),
   eliminating all `1/b` blowup as `b → 0⁺` (`kb = 0`) while keeping the inner argument
   within `|b d| ≤ 3/4` across the entire domain `c ∈ [0, 7/4]`.
2. Secant-tangent quadratic majorant (`secant_tangent_rpow_affine`, valid for `p = (1 - b)/b ≥ 39/11 ≥ 3`)
   on each pair `(k, 4 - k)` (`k ∈ {0, 1}`) and midpoint `k = 2`.
3. Exact odd-subspace `S¹` quadratic form `(u₀, u₁)` combined with Cauchy–Schwarz on `r = √(w₀² + w₁²) ∈ [0, 1]`,
   certified via `sylv_s1_le` and degree-4 / degree-8 Bernstein positivity (`bern4Pos`, `bern8Pos`)
   on `[0, 1/4]`, `[1/4, 1/2]`, and `[1/2, 1]`.
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

open Finset Real
open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

/-! ### 1. Strict WHNF `IAff` combinators & CPS peelers -/

def addA (a b : IAff) : IAff := bindA (a.add b) id
def subA (a b : IAff) : IAff := bindA (a.sub b) id
def negA (a : IAff) : IAff := bindA a.neg id
def mulA (a b : IAff) : IAff := bindA (a.mul b) id
def sqA (a : IAff) : IAff := bindA a.sq id
def scaleA (a : IAff) (num : ℤ) (den : ℤ := 1) : IAff := bindA (a.scale num den) id
def invA (a : IAff) : IAff := bindA a.inv id
def divA (a b : IAff) : IAff := bindA (a.div b) id

@[simp] theorem addA_eq (a b : IAff) : addA a b = a.add b := by simp [addA]
@[simp] theorem subA_eq (a b : IAff) : subA a b = a.sub b := by simp [subA]
@[simp] theorem negA_eq (a : IAff) : negA a = a.neg := by simp [negA]
@[simp] theorem mulA_eq (a b : IAff) : mulA a b = a.mul b := by simp [mulA]
@[simp] theorem sqA_eq (a : IAff) : sqA a = a.sq := by simp [sqA]
@[simp] theorem scaleA_eq (a : IAff) (num den : ℤ) : scaleA a num den = a.scale num den := by simp [scaleA]
@[simp] theorem invA_eq (a : IAff) : invA a = a.inv := by simp [invA]
@[simp] theorem divA_eq (a b : IAff) : divA a b = a.div b := by simp [divA]

theorem peelBindA {x : IAff} {k : IAff → Bool} (h : bindA x k = true) :
    ∃ y : IAff, x = y ∧ k y = true :=
  ⟨x, rfl, by rwa [bindA_eq] at h⟩

theorem peelBindAOpt {α : Type} {x : IAff} {k : IAff → Option α} {r : α}
    (h : bindA x k = some r) : ∃ y : IAff, x = y ∧ k y = some r :=
  ⟨x, rfl, by rwa [bindA_eq] at h⟩

theorem mem_addA {a b : IAff} {t x y : ℝ} (ha : a.Mem t x) (hb : b.Mem t y) :
    (addA a b).Mem t (x + y) := by rw [addA_eq]; exact IAff.mem_add ha hb

theorem mem_subA {a b : IAff} {t x y : ℝ} (ha : a.Mem t x) (hb : b.Mem t y) :
    (subA a b).Mem t (x - y) := by rw [subA_eq]; exact IAff.mem_sub ha hb

theorem mem_negA {a : IAff} {t x : ℝ} (ha : a.Mem t x) :
    (negA a).Mem t (-x) := by rw [negA_eq]; exact IAff.mem_neg ha

theorem mem_mulA {a b : IAff} {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hb : b.Mem t y) :
    (mulA a b).Mem t (x * y) := by rw [mulA_eq]; exact IAff.mem_mul ht0 ht1 ha hb

theorem mem_sqA {a : IAff} {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.Mem t x) :
    (sqA a).Mem t (x ^ 2) := by rw [sqA_eq]; exact IAff.mem_sq ht0 ht1 ha

theorem mem_scaleA {a : IAff} {t x : ℝ} {num den : ℤ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hden : 0 < den) (ha : a.Mem t x) :
    (scaleA a num den).Mem t (x * ((num : ℝ) / (den : ℝ))) := by
  rw [scaleA_eq]; exact IAff.mem_scale ht0 ht1 hden ha

theorem mem_divA {a b : IAff} {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a.Mem t x) (hb : b.Mem t y) (hlo : 0 < b.lo) :
    (divA a b).Mem t (x / y) := by
  rw [divA_eq, IAff.div, div_eq_mul_inv]
  exact IAff.mem_mul ht0 ht1 ha (IAff.mem_inv ht0 ht1 hb hlo)

/-! ### 2. Wide non-singular `log(1 + b y) / b` via square-root argument reduction -/

def log1pDivBWide (yA b_iv : IAff) (bR : ℤ) : Option IAff :=
  bindA (addA (IAff.const 1) (mulA b_iv yA)) fun uA =>
  if uA.lo ≤ 0 then none
  else
    bindA (sqrtA uA) fun suA =>
    if suA.lo ≤ 0 then none
    else
      bindA (addA suA (IAff.const 1)) fun den =>
      if den.lo ≤ 0 then none
      else
        match log1pDivBA (divA yA den) b_iv bR with
        | none => none
        | some lh => some (scaleA lh 2 1)

theorem mem_log1pDivBWide {yA b_iv res : IAff} {bR : ℤ} {t y b : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb0 : 0 < b) (hb_hi : b ≤ (bR : ℝ) / (S : ℝ))
    (hy : yA.Mem t y) (hb : b_iv.Mem t b)
    (hres : log1pDivBWide yA b_iv bR = some res) :
    0 < 1 + b * y ∧ res.Mem t (Real.log (1 + b * y) / b) := by
  unfold log1pDivBWide at hres
  rcases peelBindAOpt hres with ⟨uA, huA_eq, hres⟩
  rcases ite_none_some hres with ⟨huA_lo, hres⟩
  have huA_pos : 0 < uA.lo := not_le.mp huA_lo
  have huA_mem : uA.Mem t (1 + b * y) := by
    rw [← huA_eq]
    simpa using mem_addA (IAff.mem_const 1 t) (mem_mulA ht0 ht1 hb hy)
  have h1by_pos : 0 < 1 + b * y := IAff.lo_pos ht0 ht1 huA_mem huA_pos
  rcases peelBindAOpt hres with ⟨suA, hsuA_eq, hres⟩
  rcases ite_none_some hres with ⟨hsuA_lo, hres⟩
  have hsuA_pos : 0 < suA.lo := not_le.mp hsuA_lo
  have hsuA_lo' : 0 < (sqrtA uA).lo := by rwa [hsuA_eq]
  have hsuA_mem : suA.Mem t (Real.sqrt (1 + b * y)) := by
    rw [← hsuA_eq]
    exact mem_sqrtA ht0 ht1 huA_mem hsuA_lo'
  rcases peelBindAOpt hres with ⟨den, hden_eq, hres⟩
  rcases ite_none_some hres with ⟨hden_lo, hres⟩
  have hden_pos : 0 < den.lo := not_le.mp hden_lo
  have hden_mem : den.Mem t (Real.sqrt (1 + b * y) + 1) := by
    rw [← hden_eq]
    simpa using mem_addA hsuA_mem (IAff.mem_const 1 t)
  cases hlh_eq : log1pDivBA (divA yA den) b_iv bR with
  | none => rw [hlh_eq] at hres; cases hres
  | some lh =>
    rw [hlh_eq] at hres
    injection hres with hres_eq
    have hd_mem : (divA yA den).Mem t (y / (Real.sqrt (1 + b * y) + 1)) :=
      mem_divA ht0 ht1 hy hden_mem hden_pos
    obtain ⟨_, hlh_mem⟩ := mem_log1pDivBA ht0 ht1 hb0 hb_hi hd_mem hb hlh_eq
    refine ⟨h1by_pos, ?_⟩
    rw [← hres_eq]
    have hsc := mem_scaleA (num := 2) (den := 1) ht0 ht1 (by norm_num) hlh_mem
    have hden_real_pos : 0 < Real.sqrt (1 + b * y) + 1 := by positivity
    have hsqrt_id : 1 + b * (y / (Real.sqrt (1 + b * y) + 1)) = Real.sqrt (1 + b * y) := by
      have hsq : Real.sqrt (1 + b * y) ^ 2 = 1 + b * y := Real.sq_sqrt h1by_pos.le
      apply eq_of_sub_eq_zero
      field_simp [hden_real_pos.ne']
      linarith only [hsq]
    have hlog_id :
        (Real.log (1 + b * (y / (Real.sqrt (1 + b * y) + 1))) / b) * ((2 : ℤ) / (1 : ℤ) : ℝ) =
        Real.log (1 + b * y) / b := by
      rw [hsqrt_id, Real.log_sqrt h1by_pos.le]
      push_cast; ring
    rwa [hlog_id] at hsc

/-! ### 3. Secant-tangent quadratic majorant enclosure for `((1 + b c x) / R)^((1 - b)/b)` -/

def secantCoeffs (cA b_iv one_sub_b half_log_den : IAff) (bR cL XRk : ℤ) :
    Option (IAff × IAff × IAff) :=
  bindZ (if cL > (3 * S) / 10 then -(XRk / 2) else 0) fun x0 =>
  bindZ (XRk - x0) fun L =>
  if L ≤ 0 then none
  else
    bindA (scaleA cA x0 S) fun cx0 =>
    match log1pDivBWide cx0 b_iv bR with
    | none => none
    | some l0 =>
      match expA (mulA one_sub_b (subA l0 half_log_den)) with
      | none => none
      | some phi0 =>
        bindA (scaleA cA XRk S) fun cx1 =>
        match log1pDivBWide cx1 b_iv bR with
        | none => none
        | some l1 =>
          match expA (mulA one_sub_b (subA l1 half_log_den)) with
          | none => none
          | some phi1 =>
            bindA (addA (IAff.const 1) (mulA b_iv cx0)) fun u0n =>
            if u0n.lo ≤ 0 then none
            else
              bindA (mulA (divA (mulA one_sub_b cA) u0n) phi0) fun dphi0 =>
              bindA (subA (subA phi1 phi0) (scaleA dphi0 L S)) fun numC =>
              bindA (scaleA (scaleA numC S L) S L) fun C2r =>
              bindA (addA (subA phi0 (scaleA dphi0 x0 S))
                          (scaleA (scaleA C2r x0 S) x0 S)) fun akr =>
              bindA (subA dphi0 (scaleA C2r (2 * x0) S)) fun bkr =>
              some (iaPosHi akr, iaAbsHi bkr, iaPosHi C2r)

private theorem rpow_ratio_eq_exp {b c z : ℝ} (hb0 : 0 < b) (h1bcz : 0 < 1 + b * (c * z))
    (h1bc2 : 0 < 1 + b * c ^ 2) :
    ((1 + b * c * z) / Real.sqrt (1 + b * c ^ 2)) ^ ((1 - b) / b) =
      Real.exp ((1 - b) * (Real.log (1 + b * (c * z)) / b -
        (Real.log (1 + b * c ^ 2) / b) * ((1 : ℝ) / 2))) := by
  have hR : 0 < Real.sqrt (1 + b * c ^ 2) := Real.sqrt_pos.mpr h1bc2
  have hu : 0 < (1 + b * c * z) / Real.sqrt (1 + b * c ^ 2) :=
    div_pos (by simpa [mul_assoc] using h1bcz) hR
  rw [Real.rpow_def_of_pos hu]
  congr 1
  rw [Real.log_div (by simpa [mul_assoc] using h1bcz.ne') hR.ne', Real.log_sqrt h1bc2.le]
  have hmul : b * c * z = b * (c * z) := mul_assoc b c z
  rw [hmul]
  field_simp [hb0.ne']

theorem secantCoeffs_sound {cA b_iv one_sub_b half_log_den Ah Bh Ch : IAff}
    {bR cL XRk : ℤ} {t b c : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb0 : 0 < b) (hb_le : b ≤ 11 / 50)
    (hb_hi : b ≤ (bR : ℝ) / (S : ℝ)) (hc0 : 0 ≤ c)
    (hcA : cA.Mem t c) (hbA : b_iv.Mem t b) (h1bA : one_sub_b.Mem t (1 - b))
    (hhld : half_log_den.Mem t ((Real.log (1 + b * c ^ 2) / b) * ((1 : ℝ) / 2)))
    (hres : secantCoeffs cA b_iv one_sub_b half_log_den bR cL XRk = some (Ah, Bh, Ch)) :
    ∃ ak bk C2 A B C : ℝ,
      ak ≤ A ∧ |bk| ≤ B ∧ 0 ≤ C2 ∧ C2 ≤ C ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      Ah.Mem t A ∧ Bh.Mem t B ∧ Ch.Mem t C ∧
      ∀ x : ℝ, x ≤ (XRk : ℝ) / (S : ℝ) → 0 < 1 + b * c * x →
        ((1 + b * c * x) / Real.sqrt (1 + b * c ^ 2)) ^ ((1 - b) / b) ≤
          ak + bk * x + C2 * x ^ 2 := by
  have hS := S_real_pos
  have hSi := S_int_pos
  have h1bc2 : 0 < 1 + b * c ^ 2 := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb0.le (sq_nonneg c))
  have hR_pos : 0 < Real.sqrt (1 + b * c ^ 2) := Real.sqrt_pos.mpr h1bc2
  unfold secantCoeffs at hres
  rcases peelBindZOpt hres with ⟨x0, _, hres⟩
  rcases peelBindZOpt hres with ⟨L, hL_eq, hres⟩
  rcases ite_none_some hres with ⟨hL_le, hres⟩
  have hL_pos : 0 < L := not_le.mp hL_le
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Int.cast_pos.mpr hL_pos
  rcases peelBindAOpt hres with ⟨cx0, hcx0_eq, hres⟩
  set x0_r : ℝ := (x0 : ℝ) / (S : ℝ)
  set x1_r : ℝ := (XRk : ℝ) / (S : ℝ)
  have hcx0_mem : cx0.Mem t (c * x0_r) := by
    rw [← hcx0_eq]; exact mem_scaleA ht0 ht1 hSi hcA
  cases hl0_eq : log1pDivBWide cx0 b_iv bR with
  | none => rw [hl0_eq] at hres; cases hres
  | some l0 =>
    rw [hl0_eq] at hres; dsimp only at hres
    obtain ⟨h1bcx0_pos, hl0_mem⟩ := mem_log1pDivBWide ht0 ht1 hb0 hb_hi hcx0_mem hbA hl0_eq
    cases hphi0_eq : expA (mulA one_sub_b (subA l0 half_log_den)) with
    | none => rw [hphi0_eq] at hres; cases hres
    | some phi0 =>
      rw [hphi0_eq] at hres; dsimp only at hres
      set phi0_r : ℝ := ((1 + b * c * x0_r) / Real.sqrt (1 + b * c ^ 2)) ^ ((1 - b) / b)
      have hphi0_mem : phi0.Mem t phi0_r := by
        have hexp_arg := mem_mulA ht0 ht1 h1bA (mem_subA hl0_mem hhld)
        have hm := mem_expA ht0 ht1 hexp_arg hphi0_eq
        rwa [← rpow_ratio_eq_exp hb0 h1bcx0_pos h1bc2] at hm
      rcases peelBindAOpt hres with ⟨cx1, hcx1_eq, hres⟩
      have hcx1_mem : cx1.Mem t (c * x1_r) := by
        rw [← hcx1_eq]; exact mem_scaleA ht0 ht1 hSi hcA
      cases hl1_eq : log1pDivBWide cx1 b_iv bR with
      | none => rw [hl1_eq] at hres; cases hres
      | some l1 =>
        rw [hl1_eq] at hres; dsimp only at hres
        obtain ⟨h1bcx1_pos, hl1_mem⟩ := mem_log1pDivBWide ht0 ht1 hb0 hb_hi hcx1_mem hbA hl1_eq
        cases hphi1_eq : expA (mulA one_sub_b (subA l1 half_log_den)) with
        | none => rw [hphi1_eq] at hres; cases hres
        | some phi1 =>
          rw [hphi1_eq] at hres; dsimp only at hres
          set phi1_r : ℝ := ((1 + b * c * x1_r) / Real.sqrt (1 + b * c ^ 2)) ^ ((1 - b) / b)
          have hphi1_mem : phi1.Mem t phi1_r := by
            have hexp_arg := mem_mulA ht0 ht1 h1bA (mem_subA hl1_mem hhld)
            have hm := mem_expA ht0 ht1 hexp_arg hphi1_eq
            rwa [← rpow_ratio_eq_exp hb0 h1bcx1_pos h1bc2] at hm
          rcases peelBindAOpt hres with ⟨u0n, hu0n_eq, hres⟩
          rcases ite_none_some hres with ⟨hu0n_le, hres⟩
          have hu0n_pos : 0 < u0n.lo := not_le.mp hu0n_le
          have hu0n_mem : u0n.Mem t (1 + b * (c * x0_r)) := by
            rw [← hu0n_eq]; simpa using mem_addA (IAff.mem_const 1 t) (mem_mulA ht0 ht1 hbA hcx0_mem)
          rcases peelBindAOpt hres with ⟨dphi0, hdphi0_eq, hres⟩
          rcases peelBindAOpt hres with ⟨numC, hnumC_eq, hres⟩
          rcases peelBindAOpt hres with ⟨C2r, hC2r_eq, hres⟩
          rcases peelBindAOpt hres with ⟨akr, hakr_eq, hres⟩
          rcases peelBindAOpt hres with ⟨bkr, hbkr_eq, hres⟩
          injection hres with hpair_eq
          have hAh_eq : iaPosHi akr = Ah := congrArg Prod.fst hpair_eq
          have hBh_eq : iaAbsHi bkr = Bh := congrArg (fun p ↦ p.2.1) hpair_eq
          have hCh_eq : iaPosHi C2r = Ch := congrArg (fun p ↦ p.2.2) hpair_eq
          clear hpair_eq
          set p_r : ℝ := (1 - b) / b
          set R_r : ℝ := Real.sqrt (1 + b * c ^ 2)
          set α_r : ℝ := 1 / R_r
          set β_r : ℝ := b * c / R_r
          set dphi0_r : ℝ := p_r * β_r * (α_r + β_r * x0_r) ^ (p_r - 1)
          set C2_r : ℝ := (phi1_r - phi0_r - dphi0_r * (x1_r - x0_r)) / (x1_r - x0_r) ^ 2
          set ak_r : ℝ := phi0_r - dphi0_r * x0_r + C2_r * x0_r ^ 2
          set bk_r : ℝ := dphi0_r - 2 * C2_r * x0_r
          have hαβ_eq : ∀ z : ℝ, α_r + β_r * z = (1 + b * c * z) / R_r := fun z ↦ by
            simp only [α_r, β_r]; field_simp [hR_pos.ne']
          have hu0_pos : 0 < α_r + β_r * x0_r := by
            rw [hαβ_eq]; exact div_pos (by simpa [mul_assoc] using h1bcx0_pos) hR_pos
          have hdphi0_id : (((1 - b) * c) / (1 + b * (c * x0_r))) * phi0_r = dphi0_r := by
            have h1 : (α_r + β_r * x0_r) ^ (p_r - 1) = (α_r + β_r * x0_r) ^ p_r / (α_r + β_r * x0_r) :=
              Real.rpow_sub_one hu0_pos.ne' p_r
            have h2 : (α_r + β_r * x0_r) ^ p_r = phi0_r := by simp only [phi0_r, p_r, R_r, hαβ_eq]
            simp only [dphi0_r]
            rw [h1, h2, hαβ_eq]
            simp only [p_r, β_r]
            have h1bcx0_ne : 1 + b * c * x0_r ≠ 0 := by simpa [mul_assoc] using h1bcx0_pos.ne'
            have h1bcx0_ne' : 1 + b * (c * x0_r) ≠ 0 := h1bcx0_pos.ne'
            field_simp [hb0.ne', hR_pos.ne', h1bcx0_ne, h1bcx0_ne']
          have hdphi0_mem : dphi0.Mem t dphi0_r := by
            rw [← hdphi0_eq, ← hdphi0_id]
            exact mem_mulA ht0 ht1 (mem_divA ht0 ht1 (mem_mulA ht0 ht1 h1bA hcA) hu0n_mem hu0n_pos) hphi0_mem
          have hL_real : x1_r - x0_r = (L : ℝ) / (S : ℝ) := by
            simp only [x1_r, x0_r]; rw [← hL_eq]; push_cast; ring
          have hnumC_mem : numC.Mem t (phi1_r - phi0_r - dphi0_r * (x1_r - x0_r)) := by
            rw [← hnumC_eq, hL_real]
            exact mem_subA (mem_subA hphi1_mem hphi0_mem) (mem_scaleA ht0 ht1 hSi hdphi0_mem)
          have hC2r_mem : C2r.Mem t C2_r := by
            rw [← hC2r_eq]
            have hm := mem_scaleA (num := S) ht0 ht1 hL_pos (mem_scaleA (num := S) ht0 ht1 hL_pos hnumC_mem)
            have hid : (phi1_r - phi0_r - dphi0_r * (x1_r - x0_r)) * ((S : ℝ) / (L : ℝ)) * ((S : ℝ) / (L : ℝ)) = C2_r := by
              simp only [C2_r]; rw [hL_real]; field_simp [hS.ne', hLR_pos.ne']
            rwa [hid] at hm
          have hakr_mem : akr.Mem t ak_r := by
            rw [← hakr_eq]
            have h1 := mem_subA hphi0_mem (mem_scaleA (num := x0) ht0 ht1 hSi hdphi0_mem)
            have h2 := mem_scaleA (num := x0) ht0 ht1 hSi (mem_scaleA (num := x0) ht0 ht1 hSi hC2r_mem)
            have hm := mem_addA h1 h2
            have hid : phi0_r - dphi0_r * ((x0 : ℝ) / (S : ℝ)) + C2_r * ((x0 : ℝ) / (S : ℝ)) * ((x0 : ℝ) / (S : ℝ)) = ak_r := by
              simp only [ak_r, x0_r]; ring
            rwa [hid] at hm
          have hbkr_mem : bkr.Mem t bk_r := by
            rw [← hbkr_eq]
            have hm := mem_subA hdphi0_mem (mem_scaleA (num := 2 * x0) ht0 ht1 hSi hC2r_mem)
            have hid : dphi0_r - C2_r * (((2 * x0 : ℤ) : ℝ) / (S : ℝ)) = bk_r := by
              simp only [bk_r, x0_r]; push_cast; ring
            rwa [hid] at hm
          obtain ⟨A, hA0, hak_le, hA_mem⟩ := mem_iaPosHi ht0 ht1 hakr_mem
          obtain ⟨B, hbk_abs, hB_mem⟩ := mem_iaAbsHi ht0 ht1 hbkr_mem
          obtain ⟨C, hC0, hC2_le, hC_mem⟩ := mem_iaPosHi ht0 ht1 hC2r_mem
          rw [hAh_eq] at hA_mem
          rw [hBh_eq] at hB_mem
          rw [hCh_eq] at hC_mem
          have hB0 : 0 ≤ B := (abs_nonneg bk_r).trans hbk_abs
          have hp_ge3 : 3 ≤ p_r := by
            simp only [p_r]; rw [le_div_iff₀ hb0]; linarith only [hb_le]
          have hβ_nn : 0 ≤ β_r := div_nonneg (mul_nonneg hb0.le hc0) hR_pos.le
          have hx01 : x0_r < x1_r := by
            have : 0 < x1_r - x0_r := by rw [hL_real]; exact div_pos hLR_pos hS
            linarith only [this]
          have hC2_nn : 0 ≤ C2_r := by
            simpa only [C2_r, phi1_r, phi0_r, dphi0_r, p_r, R_r, hαβ_eq] using
              (secant_tangent_rpow_affine (x := x0_r) hp_ge3 hβ_nn hx01 hu0_pos hu0_pos hx01.le).1
          refine ⟨ak_r, bk_r, C2_r, A, B, C, hak_le, hbk_abs, hC2_nn, hC2_le, hA0, hB0, hC0,
            hA_mem, hB_mem, hC_mem, ?_⟩
          intro x hxx1 h1bcx
          have hu_pos : 0 < α_r + β_r * x := by rw [hαβ_eq]; exact div_pos h1bcx hR_pos
          have hst := (secant_tangent_rpow_affine hp_ge3 hβ_nn hx01 hu0_pos hu_pos hxx1).2
          have hphi_eq : (α_r + β_r * x) ^ p_r = ((1 + b * c * x) / Real.sqrt (1 + b * c ^ 2)) ^ ((1 - b) / b) := by
            simp only [p_r, R_r, hαβ_eq]
          have hquad_eq : phi0_r + dphi0_r * (x - x0_r) + C2_r * (x - x0_r) ^ 2 =
              ak_r + bk_r * x + C2_r * x ^ 2 := by
            simp only [ak_r, bk_r]; ring
          have hst' : phi0_r + dphi0_r * (x - x0_r) + C2_r * (x - x0_r) ^ 2 ≥ (α_r + β_r * x) ^ p_r := by
            simpa only [phi0_r, phi1_r, dphi0_r, C2_r, p_r, R_r, hαβ_eq] using hst
          linarith only [hst', hphi_eq, hquad_eq]

/-! ### 4. Degree-4 & degree-8 `IAff` polynomials, sub-interval shifts, and Bernstein checks -/

structure Poly4 where
  c0 : IAff
  c1 : IAff
  c2 : IAff
  c3 : IAff
  c4 : IAff

def Poly4.Mem (P : Poly4) (t a0 a1 a2 a3 a4 : ℝ) : Prop :=
  P.c0.Mem t a0 ∧ P.c1.Mem t a1 ∧ P.c2.Mem t a2 ∧ P.c3.Mem t a3 ∧ P.c4.Mem t a4

def poly4Eval (a0 a1 a2 a3 a4 r : ℝ) : ℝ :=
  a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 + a4 * r ^ 4

structure Poly8 where
  d0 : IAff
  d1 : IAff
  d2 : IAff
  d3 : IAff
  d4 : IAff
  d5 : IAff
  d6 : IAff
  d7 : IAff
  d8 : IAff

def Poly8.Mem (D : Poly8) (t b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℝ) : Prop :=
  D.d0.Mem t b0 ∧ D.d1.Mem t b1 ∧ D.d2.Mem t b2 ∧ D.d3.Mem t b3 ∧
  D.d4.Mem t b4 ∧ D.d5.Mem t b5 ∧ D.d6.Mem t b6 ∧ D.d7.Mem t b7 ∧ D.d8.Mem t b8

def bern4Pos (P : Poly4) : Bool :=
  (scaleA P.c0 12 1).lo > 0 &&
  (addA (scaleA P.c0 12 1) (scaleA P.c1 3 1)).lo > 0 &&
  (addA (addA (scaleA P.c0 12 1) (scaleA P.c1 6 1)) (scaleA P.c2 2 1)).lo > 0 &&
  (addA (addA (addA (scaleA P.c0 12 1) (scaleA P.c1 9 1)) (scaleA P.c2 6 1)) (scaleA P.c3 3 1)).lo > 0 &&
  (scaleA (addA (addA (addA (addA P.c0 P.c1) P.c2) P.c3) P.c4) 12 1).lo > 0

theorem bern4Pos_sound {P : Poly4} {t a0 a1 a2 a3 a4 s : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hP : P.Mem t a0 a1 a2 a3 a4) (hok : bern4Pos P = true) :
    0 < poly4Eval a0 a1 a2 a3 a4 s := by
  unfold bern4Pos at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] at hok
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hok
  obtain ⟨m0, m1, m2, m3, m4⟩ := hP
  have hsc : ∀ {c : IAff} {x : ℝ} (k : ℤ), c.Mem t x → (scaleA c k 1).Mem t ((k : ℝ) * x) := by
    intro c x k hc
    convert mem_scaleA (num := k) (den := 1) ht0 ht1 one_pos hc using 1
    push_cast; ring
  refine bern4_pos_of_coeffs hs0 hs1 ?_ ?_ ?_ ?_ ?_
  · exact IAff.lo_pos ht0 ht1 (by simpa using hsc 12 m0) h0
  · exact IAff.lo_pos ht0 ht1 (by simpa using mem_addA (hsc 12 m0) (hsc 3 m1)) h1
  · exact IAff.lo_pos ht0 ht1 (by simpa using mem_addA (mem_addA (hsc 12 m0) (hsc 6 m1)) (hsc 2 m2)) h2
  · exact IAff.lo_pos ht0 ht1
      (by simpa using mem_addA (mem_addA (mem_addA (hsc 12 m0) (hsc 9 m1)) (hsc 6 m2)) (hsc 3 m3)) h3
  · exact IAff.lo_pos ht0 ht1
      (by simpa using hsc 12 (mem_addA (mem_addA (mem_addA (mem_addA m0 m1) m2) m3) m4)) h4

def bern8Pos (D : Poly8) : Bool :=
  (scaleA D.d0 280 1).lo > 0 &&
  (addA (scaleA D.d0 280 1) (scaleA D.d1 35 1)).lo > 0 &&
  (addA (addA (scaleA D.d0 280 1) (scaleA D.d1 70 1)) (scaleA D.d2 10 1)).lo > 0 &&
  (addA (addA (addA (scaleA D.d0 280 1) (scaleA D.d1 105 1)) (scaleA D.d2 30 1)) (scaleA D.d3 5 1)).lo > 0 &&
  (addA (addA (addA (addA (scaleA D.d0 280 1) (scaleA D.d1 140 1)) (scaleA D.d2 60 1)) (scaleA D.d3 20 1)) (scaleA D.d4 4 1)).lo > 0 &&
  (addA (addA (addA (addA (addA (scaleA D.d0 280 1) (scaleA D.d1 175 1)) (scaleA D.d2 100 1)) (scaleA D.d3 50 1)) (scaleA D.d4 20 1)) (scaleA D.d5 5 1)).lo > 0 &&
  (addA (addA (addA (addA (addA (addA (scaleA D.d0 280 1) (scaleA D.d1 210 1)) (scaleA D.d2 150 1)) (scaleA D.d3 100 1)) (scaleA D.d4 60 1)) (scaleA D.d5 30 1)) (scaleA D.d6 10 1)).lo > 0 &&
  (addA (addA (addA (addA (addA (addA (addA (scaleA D.d0 280 1) (scaleA D.d1 245 1)) (scaleA D.d2 210 1)) (scaleA D.d3 175 1)) (scaleA D.d4 140 1)) (scaleA D.d5 105 1)) (scaleA D.d6 70 1)) (scaleA D.d7 35 1)).lo > 0 &&
  (scaleA (addA (addA (addA (addA (addA (addA (addA (addA D.d0 D.d1) D.d2) D.d3) D.d4) D.d5) D.d6) D.d7) D.d8) 280 1).lo > 0

theorem bern8Pos_sound {D : Poly8} {t b0 b1 b2 b3 b4 b5 b6 b7 b8 s : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hD : D.Mem t b0 b1 b2 b3 b4 b5 b6 b7 b8) (hok : bern8Pos D = true) :
    0 < b0 + b1 * s + b2 * s ^ 2 + b3 * s ^ 3 + b4 * s ^ 4 +
        b5 * s ^ 5 + b6 * s ^ 6 + b7 * s ^ 7 + b8 * s ^ 8 := by
  unfold bern8Pos at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hok
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8⟩ := hD
  have hsc : ∀ {c : IAff} {x : ℝ} (k : ℤ), c.Mem t x → (scaleA c k 1).Mem t ((k : ℝ) * x) := by
    intro c x k hc
    convert mem_scaleA (num := k) (den := 1) ht0 ht1 one_pos hc using 1
    push_cast; ring
  refine bern8_pos_of_coeffs hs0 hs1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact IAff.lo_pos ht0 ht1 (by simpa using hsc 280 m0) h0
  · exact IAff.lo_pos ht0 ht1 (by simpa using mem_addA (hsc 280 m0) (hsc 35 m1)) h1
  · exact IAff.lo_pos ht0 ht1 (by simpa using mem_addA (mem_addA (hsc 280 m0) (hsc 70 m1)) (hsc 10 m2)) h2
  · exact IAff.lo_pos ht0 ht1
      (by simpa using mem_addA (mem_addA (mem_addA (hsc 280 m0) (hsc 105 m1)) (hsc 30 m2)) (hsc 5 m3)) h3
  · exact IAff.lo_pos ht0 ht1
      (by simpa using mem_addA (mem_addA (mem_addA (mem_addA (hsc 280 m0) (hsc 140 m1)) (hsc 60 m2)) (hsc 20 m3)) (hsc 4 m4)) h4
  · exact IAff.lo_pos ht0 ht1
      (by simpa using mem_addA (mem_addA (mem_addA (mem_addA (mem_addA (hsc 280 m0) (hsc 175 m1)) (hsc 100 m2)) (hsc 50 m3)) (hsc 20 m4)) (hsc 5 m5)) h5
  · exact IAff.lo_pos ht0 ht1
      (by simpa using mem_addA (mem_addA (mem_addA (mem_addA (mem_addA (mem_addA (hsc 280 m0) (hsc 210 m1)) (hsc 150 m2)) (hsc 100 m3)) (hsc 60 m4)) (hsc 30 m5)) (hsc 10 m6)) h6
  · exact IAff.lo_pos ht0 ht1
      (by simpa using mem_addA (mem_addA (mem_addA (mem_addA (mem_addA (mem_addA (mem_addA (hsc 280 m0) (hsc 245 m1)) (hsc 210 m2)) (hsc 175 m3)) (hsc 140 m4)) (hsc 105 m5)) (hsc 70 m6)) (hsc 35 m7)) h7
  · exact IAff.lo_pos ht0 ht1
      (by simpa using hsc 280 (mem_addA (mem_addA (mem_addA (mem_addA (mem_addA (mem_addA (mem_addA (mem_addA m0 m1) m2) m3) m4) m5) m6) m7) m8)) h8

def mulSubSq4 (A B C : Poly4) : Poly8 :=
  let tr (a b c d : IAff) : IAff := subA (mulA a b) (mulA c d)
  { d0 := tr A.c0 B.c0 C.c0 C.c0
    d1 := addA (tr A.c0 B.c1 C.c0 C.c1) (tr A.c1 B.c0 C.c1 C.c0)
    d2 := addA (tr A.c0 B.c2 C.c0 C.c2) (addA (tr A.c1 B.c1 C.c1 C.c1) (tr A.c2 B.c0 C.c2 C.c0))
    d3 := addA (tr A.c0 B.c3 C.c0 C.c3) (addA (tr A.c1 B.c2 C.c1 C.c2) (addA (tr A.c2 B.c1 C.c2 C.c1) (tr A.c3 B.c0 C.c3 C.c0)))
    d4 := addA (tr A.c0 B.c4 C.c0 C.c4) (addA (tr A.c1 B.c3 C.c1 C.c3) (addA (tr A.c2 B.c2 C.c2 C.c2) (addA (tr A.c3 B.c1 C.c3 C.c1) (tr A.c4 B.c0 C.c4 C.c0))))
    d5 := addA (tr A.c1 B.c4 C.c1 C.c4) (addA (tr A.c2 B.c3 C.c2 C.c3) (addA (tr A.c3 B.c2 C.c3 C.c2) (tr A.c4 B.c1 C.c4 C.c1)))
    d6 := addA (tr A.c2 B.c4 C.c2 C.c4) (addA (tr A.c3 B.c3 C.c3 C.c3) (tr A.c4 B.c2 C.c4 C.c2))
    d7 := addA (tr A.c3 B.c4 C.c3 C.c4) (tr A.c4 B.c3 C.c4 C.c3)
    d8 := tr A.c4 B.c4 C.c4 C.c4 }

theorem mulSubSq4_bern8Pos_sound {A B C : Poly4}
    {t a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 s : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hA : A.Mem t a0 a1 a2 a3 a4) (hB : B.Mem t b0 b1 b2 b3 b4) (hC : C.Mem t c0 c1 c2 c3 c4)
    (hok : bern8Pos (mulSubSq4 A B C) = true) :
    0 < poly4Eval a0 a1 a2 a3 a4 s * poly4Eval b0 b1 b2 b3 b4 s -
        (poly4Eval c0 c1 c2 c3 c4 s) ^ 2 := by
  obtain ⟨ma0, ma1, ma2, ma3, ma4⟩ := hA
  obtain ⟨mb0, mb1, mb2, mb3, mb4⟩ := hB
  obtain ⟨mc0, mc1, mc2, mc3, mc4⟩ := hC
  have htr : ∀ {p q r w : IAff} {vp vq vr vw : ℝ},
      p.Mem t vp → q.Mem t vq → r.Mem t vr → w.Mem t vw →
      (subA (mulA p q) (mulA r w)).Mem t (vp * vq - vr * vw) := fun hp hq hr hw ↦
    mem_subA (mem_mulA ht0 ht1 hp hq) (mem_mulA ht0 ht1 hr hw)
  have hD : (mulSubSq4 A B C).Mem t
      (a0 * b0 - c0 * c0)
      ((a0 * b1 - c0 * c1) + (a1 * b0 - c1 * c0))
      ((a0 * b2 - c0 * c2) + ((a1 * b1 - c1 * c1) + (a2 * b0 - c2 * c0)))
      ((a0 * b3 - c0 * c3) + ((a1 * b2 - c1 * c2) + ((a2 * b1 - c2 * c1) + (a3 * b0 - c3 * c0))))
      ((a0 * b4 - c0 * c4) + ((a1 * b3 - c1 * c3) + ((a2 * b2 - c2 * c2) + ((a3 * b1 - c3 * c1) + (a4 * b0 - c4 * c0)))))
      ((a1 * b4 - c1 * c4) + ((a2 * b3 - c2 * c3) + ((a3 * b2 - c3 * c2) + (a4 * b1 - c4 * c1))))
      ((a2 * b4 - c2 * c4) + ((a3 * b3 - c3 * c3) + (a4 * b2 - c4 * c2)))
      ((a3 * b4 - c3 * c4) + (a4 * b3 - c4 * c3))
      (a4 * b4 - c4 * c4) :=
    ⟨htr ma0 mb0 mc0 mc0,
     mem_addA (htr ma0 mb1 mc0 mc1) (htr ma1 mb0 mc1 mc0),
     mem_addA (htr ma0 mb2 mc0 mc2) (mem_addA (htr ma1 mb1 mc1 mc1) (htr ma2 mb0 mc2 mc0)),
     mem_addA (htr ma0 mb3 mc0 mc3) (mem_addA (htr ma1 mb2 mc1 mc2) (mem_addA (htr ma2 mb1 mc2 mc1) (htr ma3 mb0 mc3 mc0))),
     mem_addA (htr ma0 mb4 mc0 mc4) (mem_addA (htr ma1 mb3 mc1 mc3) (mem_addA (htr ma2 mb2 mc2 mc2) (mem_addA (htr ma3 mb1 mc3 mc1) (htr ma4 mb0 mc4 mc0)))),
     mem_addA (htr ma1 mb4 mc1 mc4) (mem_addA (htr ma2 mb3 mc2 mc3) (mem_addA (htr ma3 mb2 mc3 mc2) (htr ma4 mb1 mc4 mc1))),
     mem_addA (htr ma2 mb4 mc2 mc4) (mem_addA (htr ma3 mb3 mc3 mc3) (htr ma4 mb2 mc4 mc2)),
     mem_addA (htr ma3 mb4 mc3 mc4) (htr ma4 mb3 mc4 mc3),
     htr ma4 mb4 mc4 mc4⟩
  have hpos := bern8Pos_sound ht0 ht1 hs0 hs1 hD hok
  refine lt_of_lt_of_eq hpos ?_
  unfold poly4Eval; ring

def shift4_0_4 (P : Poly4) : Poly4 :=
  { c0 := P.c0
    c1 := scaleA P.c1 1 4
    c2 := scaleA P.c2 1 16
    c3 := scaleA P.c3 1 64
    c4 := scaleA P.c4 1 256 }

def shift4_1_4 (P : Poly4) : Poly4 :=
  { c0 := addA P.c0 (addA (scaleA P.c1 1 4) (addA (scaleA P.c2 1 16) (addA (scaleA P.c3 1 64) (scaleA P.c4 1 256))))
    c1 := addA (scaleA P.c1 1 4) (addA (scaleA P.c2 2 16) (addA (scaleA P.c3 3 64) (scaleA P.c4 4 256)))
    c2 := addA (scaleA P.c2 1 16) (addA (scaleA P.c3 3 64) (scaleA P.c4 6 256))
    c3 := addA (scaleA P.c3 1 64) (scaleA P.c4 4 256)
    c4 := scaleA P.c4 1 256 }

def shift4_1_2 (P : Poly4) : Poly4 :=
  { c0 := addA P.c0 (addA (scaleA P.c1 1 2) (addA (scaleA P.c2 1 4) (addA (scaleA P.c3 1 8) (scaleA P.c4 1 16))))
    c1 := addA (scaleA P.c1 1 2) (addA (scaleA P.c2 2 4) (addA (scaleA P.c3 3 8) (scaleA P.c4 4 16)))
    c2 := addA (scaleA P.c2 1 4) (addA (scaleA P.c3 3 8) (scaleA P.c4 6 16))
    c3 := addA (scaleA P.c3 1 8) (scaleA P.c4 4 16)
    c4 := scaleA P.c4 1 16 }

private theorem shift4_0_4_mem {P : Poly4} {t a0 a1 a2 a3 a4 : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hP : P.Mem t a0 a1 a2 a3 a4) :
    ∃ b0 b1 b2 b3 b4 : ℝ, (shift4_0_4 P).Mem t b0 b1 b2 b3 b4 ∧
      ∀ s : ℝ, poly4Eval b0 b1 b2 b3 b4 s = poly4Eval a0 a1 a2 a3 a4 (s / 4) := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := hP
  refine ⟨_, _, _, _, _, ⟨m0,
    mem_scaleA ht0 ht1 (by norm_num) m1,
    mem_scaleA ht0 ht1 (by norm_num) m2,
    mem_scaleA ht0 ht1 (by norm_num) m3,
    mem_scaleA ht0 ht1 (by norm_num) m4⟩, fun s ↦ by unfold poly4Eval; push_cast; ring⟩

private theorem shift4_1_4_mem {P : Poly4} {t a0 a1 a2 a3 a4 : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hP : P.Mem t a0 a1 a2 a3 a4) :
    ∃ b0 b1 b2 b3 b4 : ℝ, (shift4_1_4 P).Mem t b0 b1 b2 b3 b4 ∧
      ∀ s : ℝ, poly4Eval b0 b1 b2 b3 b4 s = poly4Eval a0 a1 a2 a3 a4 ((1 + s) / 4) := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := hP
  refine ⟨_, _, _, _, _,
    ⟨mem_addA m0 (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m1) (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m2) (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m3) (mem_scaleA ht0 ht1 (by norm_num) m4)))),
     mem_addA (mem_scaleA ht0 ht1 (by norm_num) m1) (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m2) (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m3) (mem_scaleA ht0 ht1 (by norm_num) m4))),
     mem_addA (mem_scaleA ht0 ht1 (by norm_num) m2) (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m3) (mem_scaleA ht0 ht1 (by norm_num) m4)),
     mem_addA (mem_scaleA ht0 ht1 (by norm_num) m3) (mem_scaleA ht0 ht1 (by norm_num) m4),
     mem_scaleA ht0 ht1 (by norm_num) m4⟩,
    fun s ↦ by unfold poly4Eval; push_cast; ring⟩

private theorem shift4_1_2_mem {P : Poly4} {t a0 a1 a2 a3 a4 : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hP : P.Mem t a0 a1 a2 a3 a4) :
    ∃ b0 b1 b2 b3 b4 : ℝ, (shift4_1_2 P).Mem t b0 b1 b2 b3 b4 ∧
      ∀ s : ℝ, poly4Eval b0 b1 b2 b3 b4 s = poly4Eval a0 a1 a2 a3 a4 ((1 + s) / 2) := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := hP
  refine ⟨_, _, _, _, _,
    ⟨mem_addA m0 (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m1) (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m2) (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m3) (mem_scaleA ht0 ht1 (by norm_num) m4)))),
     mem_addA (mem_scaleA ht0 ht1 (by norm_num) m1) (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m2) (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m3) (mem_scaleA ht0 ht1 (by norm_num) m4))),
     mem_addA (mem_scaleA ht0 ht1 (by norm_num) m2) (mem_addA (mem_scaleA ht0 ht1 (by norm_num) m3) (mem_scaleA ht0 ht1 (by norm_num) m4)),
     mem_addA (mem_scaleA ht0 ht1 (by norm_num) m3) (mem_scaleA ht0 ht1 (by norm_num) m4),
     mem_scaleA ht0 ht1 (by norm_num) m4⟩,
    fun s ↦ by unfold poly4Eval; push_cast; ring⟩

def checkSylvPoly4 (Ap Bp Cp : Poly4) : Bool :=
  let As0 := shift4_0_4 Ap
  let As1 := shift4_1_4 Ap
  let As2 := shift4_1_2 Ap
  bern4Pos As0 &&
  bern8Pos (mulSubSq4 As0 (shift4_0_4 Bp) (shift4_0_4 Cp)) &&
  bern4Pos As1 &&
  bern8Pos (mulSubSq4 As1 (shift4_1_4 Bp) (shift4_1_4 Cp)) &&
  bern4Pos As2 &&
  bern8Pos (mulSubSq4 As2 (shift4_1_2 Bp) (shift4_1_2 Cp))

theorem checkSylvPoly4_sound {Ap Bp Cp : Poly4}
    {t a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 r : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hA : Ap.Mem t a0 a1 a2 a3 a4) (hB : Bp.Mem t b0 b1 b2 b3 b4) (hC : Cp.Mem t c0 c1 c2 c3 c4)
    (hok : checkSylvPoly4 Ap Bp Cp = true) :
    0 < poly4Eval a0 a1 a2 a3 a4 r ∧
    0 < poly4Eval a0 a1 a2 a3 a4 r * poly4Eval b0 b1 b2 b3 b4 r -
        (poly4Eval c0 c1 c2 c3 c4 r) ^ 2 := by
  unfold checkSylvPoly4 at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨h4_0, h8_0⟩, h4_1⟩, h8_1⟩, h4_2⟩, h8_2⟩ := hok
  rcases le_or_gt r (1 / 4 : ℝ) with hr14 | hr14
  · set s := 4 * r
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by simp only [s]; linarith only [hr14]
    have hrs : s / 4 = r := by simp only [s]; ring
    obtain ⟨sa0, sa1, sa2, sa3, sa4, hmA, hevA⟩ := shift4_0_4_mem ht0 ht1 hA
    obtain ⟨sb0, sb1, sb2, sb3, sb4, hmB, hevB⟩ := shift4_0_4_mem ht0 ht1 hB
    obtain ⟨sc0, sc1, sc2, sc3, sc4, hmC, hevC⟩ := shift4_0_4_mem ht0 ht1 hC
    have hp1 := bern4Pos_sound ht0 ht1 hs0 hs1 hmA h4_0
    have hp2 := mulSubSq4_bern8Pos_sound ht0 ht1 hs0 hs1 hmA hmB hmC h8_0
    rw [hevA s, hrs] at hp1 hp2
    rw [hevB s, hevC s, hrs] at hp2
    exact ⟨hp1, hp2⟩
  · rcases le_or_gt r (1 / 2 : ℝ) with hr12 | hr12
    · set s := 4 * r - 1
      have hs0 : 0 ≤ s := by simp only [s]; linarith only [hr14]
      have hs1 : s ≤ 1 := by simp only [s]; linarith only [hr12]
      have hrs : (1 + s) / 4 = r := by simp only [s]; ring
      obtain ⟨sa0, sa1, sa2, sa3, sa4, hmA, hevA⟩ := shift4_1_4_mem ht0 ht1 hA
      obtain ⟨sb0, sb1, sb2, sb3, sb4, hmB, hevB⟩ := shift4_1_4_mem ht0 ht1 hB
      obtain ⟨sc0, sc1, sc2, sc3, sc4, hmC, hevC⟩ := shift4_1_4_mem ht0 ht1 hC
      have hp1 := bern4Pos_sound ht0 ht1 hs0 hs1 hmA h4_1
      have hp2 := mulSubSq4_bern8Pos_sound ht0 ht1 hs0 hs1 hmA hmB hmC h8_1
      rw [hevA s, hrs] at hp1 hp2
      rw [hevB s, hevC s, hrs] at hp2
      exact ⟨hp1, hp2⟩
    · set s := 2 * r - 1
      have hs0 : 0 ≤ s := by simp only [s]; linarith only [hr12]
      have hs1 : s ≤ 1 := by simp only [s]; linarith only [hr1]
      have hrs : (1 + s) / 2 = r := by simp only [s]; ring
      obtain ⟨sa0, sa1, sa2, sa3, sa4, hmA, hevA⟩ := shift4_1_2_mem ht0 ht1 hA
      obtain ⟨sb0, sb1, sb2, sb3, sb4, hmB, hevB⟩ := shift4_1_2_mem ht0 ht1 hB
      obtain ⟨sc0, sc1, sc2, sc3, sc4, hmC, hevC⟩ := shift4_1_2_mem ht0 ht1 hC
      have hp1 := bern4Pos_sound ht0 ht1 hs0 hs1 hmA h4_2
      have hp2 := mulSubSq4_bern8Pos_sound ht0 ht1 hs0 hs1 hmA hmB hmC h8_2
      rw [hevA s, hrs] at hp1 hp2
      rw [hevB s, hevC s, hrs] at hp2
      exact ⟨hp1, hp2⟩

/-! ### 5. Per-`b`-step context `CompactCtx` (`D = 400`, `kb ∈ {0, …, 87}`) -/

structure CompactCtx where
  bL : ℤ
  bR : ℤ
  b_iv : IAff
  one_sub_b : IAff
  invGR0 : ℤ
  invGR1 : ℤ
  invGR2 : ℤ
  XR0 : ℤ
  XR1 : ℤ
  XR2 : ℤ
  wt2_0 : ℤ
  wme0 : ℤ
  wsme3_0 : ℤ
  wme2_0 : ℤ
  wmo0 : ℤ
  wsme0 : ℤ
  w12me0 : ℤ
  wt2_1 : ℤ
  wme1 : ℤ
  wsme3_1 : ℤ
  wme2_1 : ℤ
  wmo1 : ℤ
  wsme1 : ℤ
  w12me1 : ℤ
  wme2 : ℤ
  wsme3_2 : ℤ
  wme2_2 : ℤ
  m0_00 : IAff
  m0_01 : IAff
  m0_11 : IAff
  m1_00 : IAff
  m1_01 : IAff
  m1_11 : IAff

def mkCompactCtx (kb : Nat) : Option CompactCtx :=
  bindZ (fdiv ((kb : ℤ) * S) 400) fun bL =>
  bindZ (cdiv (((kb : ℤ) + 1) * S) 400) fun bR =>
  bindZ (fdiv (bL * LN4_L) S) fun u4L =>
  bindZ (cdiv (bR * LN4_R) S) fun u4R =>
  bindZ (fdiv (bL * LN6_L) S) fun u6L =>
  bindZ (cdiv (bR * LN6_R) S) fun u6R =>
  bindZ (fdiv (bL * LN32_L) S) fun u32L =>
  bindZ (cdiv (bR * LN32_R) S) fun u32R =>
  if u6R > 16 * S || u4R > 16 * S || u32R > 16 * S then none
  else
    bindZ (expIvScalar u4L).1 fun t1L =>
    bindZ (expIvScalar u4R).2 fun t1R =>
    bindZ (expIvScalar u6L).1 fun t2L =>
    bindZ (expIvScalar u6R).2 fun t2R =>
    bindZ (expIvScalar u32L).1 fun r32L =>
    bindZ (expIvScalar u32R).2 fun r32R =>
    if t1L ≤ 0 || t2L ≤ 0 || r32L ≤ 0 then none
    else
      bindZ (cdiv (2 * S + 8 * t1R + 6 * t2R) 16) fun invGR0 =>
      bindZ (cdiv (2 * cdiv (S * S) t1L + 8 * S + 6 * r32R) 16) fun invGR1 =>
      bindZ (cdiv (2 * cdiv (S * S) t2L + 8 * cdiv (S * S) r32L + 6 * S) 16) fun invGR2 =>
      bindZ (cdiv (1 * invGR0) 16) fun wtR0 =>
      bindZ (cdiv (4 * invGR1) 16) fun wtR1 =>
      bindZ (cdiv (6 * invGR2) 16) fun wtR2 =>
      bindZ (cdiv (256 * S + 100 * bR) 1000) fun meR0 =>
      bindZ (cdiv (160 * S + 100 * bR) 1000) fun meR1 =>
      bindZ (cdiv (224 * S + 100 * bR) 1000) fun meR2 =>
      bindZ (cdiv (4192 * S - 4000 * bL) 1000) fun moR0 =>
      bindZ (cdiv (1048 * S - 200 * bL) 1000) fun moR1 =>
      bindZ (isqrtHi meR0) fun smeR0 =>
      bindZ (isqrtHi meR1) fun smeR1 =>
      bindZ (isqrtHi meR2) fun smeR2 =>
      bindZ (isqrtHi (meR0 + moR0)) fun sm2_0 =>
      bindZ (isqrtHi (meR1 + moR1)) fun sm2_1 =>
      bindZ (cdiv (sm2_0 * invGR0) S) fun XR0 =>
      bindZ (cdiv (sm2_1 * invGR1) S) fun XR1 =>
      bindZ (cdiv (smeR2 * invGR2) S) fun XR2 =>
      if XR0 ≤ 0 || XR1 ≤ 0 || XR2 ≤ 0 || XR1 > XR0 || XR2 > XR0 then none
      else
        bindZ (isqrtLo (fdiv (236 * S - 150 * bR) 1000)) fun Lo00_L =>
        bindZ (isqrtHi (cdiv (236 * S - 150 * bL) 1000)) fun Lo00_R =>
        if Lo00_L ≤ 0 then none
        else
          bindZ (fdiv (-50 * bR * S) (1000 * Lo00_L)) fun Lo10_L =>
          bindZ (cdiv (-50 * bL * S) (1000 * Lo00_R)) fun Lo10_R =>
          bindZ (isqrtLo (fdiv (26 * S) 1000 - cdiv (Lo10_L * Lo10_L) S)) fun Lo11_L =>
          bindZ (isqrtHi (cdiv (26 * S) 1000 - fdiv (Lo10_R * Lo10_R) S)) fun Lo11_R =>
          bindIv (-4 * Lo00_R - 4 * Lo10_R, -4 * Lo00_L - 4 * Lo10_L) fun v0_0 =>
          bindIv (-4 * Lo11_R, -4 * Lo11_L) fun v0_1 =>
          bindIv (-2 * Lo00_R + 2 * Lo10_L, -2 * Lo00_L + 2 * Lo10_R) fun v1_0 =>
          bindIv (2 * Lo11_L, 2 * Lo11_R) fun v1_1 =>
          bindZ (cdiv (cdiv (smeR0 * smeR0) S * smeR0) S) fun sme3_0 =>
          bindZ (cdiv (meR0 * meR0) S) fun me2_0 =>
          bindZ (cdiv (cdiv (smeR1 * smeR1) S * smeR1) S) fun sme3_1 =>
          bindZ (cdiv (meR1 * meR1) S) fun me2_1 =>
          bindZ (cdiv (cdiv (smeR2 * smeR2) S * smeR2) S) fun sme3_2 =>
          bindZ (cdiv (meR2 * meR2) S) fun me2_2 =>
          bindA (iaIv bL bR) fun b_iv =>
          some
            { bL := bL
              bR := bR
              b_iv := b_iv
              one_sub_b := subA (IAff.const 1) b_iv
              invGR0 := invGR0
              invGR1 := invGR1
              invGR2 := invGR2
              XR0 := XR0
              XR1 := XR1
              XR2 := XR2
              wt2_0 := 2 * wtR0
              wme0 := cdiv (2 * wtR0 * meR0) S
              wsme3_0 := cdiv (2 * wtR0 * sme3_0) S
              wme2_0 := cdiv (2 * wtR0 * me2_0) S
              wmo0 := cdiv (2 * wtR0 * moR0) S
              wsme0 := cdiv (6 * wtR0 * smeR0) S
              w12me0 := cdiv (12 * wtR0 * meR0) S
              wt2_1 := 2 * wtR1
              wme1 := cdiv (2 * wtR1 * meR1) S
              wsme3_1 := cdiv (2 * wtR1 * sme3_1) S
              wme2_1 := cdiv (2 * wtR1 * me2_1) S
              wmo1 := cdiv (2 * wtR1 * moR1) S
              wsme1 := cdiv (6 * wtR1 * smeR1) S
              w12me1 := cdiv (12 * wtR1 * meR1) S
              wme2 := cdiv (wtR2 * meR2) S
              wsme3_2 := cdiv (wtR2 * sme3_2) S
              wme2_2 := cdiv (wtR2 * me2_2) S
              m0_00 := iaIv (ivSq v0_0).1 (ivSq v0_0).2
              m0_01 := iaIv (ivMul v0_0 v0_1).1 (ivMul v0_0 v0_1).2
              m0_11 := iaIv (ivSq v0_1).1 (ivSq v0_1).2
              m1_00 := iaIv (ivSq v1_0).1 (ivSq v1_0).2
              m1_01 := iaIv (ivMul v1_0 v1_1).1 (ivMul v1_0 v1_1).2
              m1_11 := iaIv (ivSq v1_1).1 (ivSq v1_1).2 }

def CompactCtx.Valid (ctx : CompactCtx) (v : Param) : Prop :=
  0 ≤ ctx.bL ∧ IvMem (ctx.bL, ctx.bR) v.b ∧
  (∀ t : ℝ, ctx.b_iv.Mem t v.b) ∧
  (∀ t : ℝ, ctx.one_sub_b.Mem t (1 - v.b)) ∧
  1 / v.g 0 ≤ (ctx.invGR0 : ℝ) / S ∧
  1 / v.g 1 ≤ (ctx.invGR1 : ℝ) / S ∧
  1 / v.g 2 ≤ (ctx.invGR2 : ℝ) / S ∧
  0 < ctx.XR0 ∧ 0 < ctx.XR1 ∧ 0 < ctx.XR2 ∧ ctx.XR1 ≤ ctx.XR0 ∧ ctx.XR2 ≤ ctx.XR0 ∧
  Real.sqrt (meVal v.b 0 + moVal v.b 0) / v.g 0 ≤ (ctx.XR0 : ℝ) / S ∧
  Real.sqrt (meVal v.b 1 + moVal v.b 1) / v.g 1 ≤ (ctx.XR1 : ℝ) / S ∧
  Real.sqrt (meVal v.b 2) / v.g 2 ≤ (ctx.XR2 : ℝ) / S ∧
  2 * (1 / (16 * v.g 0)) ≤ (ctx.wt2_0 : ℝ) / S ∧
  2 * (1 / (16 * v.g 0)) * meVal v.b 0 ≤ (ctx.wme0 : ℝ) / S ∧
  2 * (1 / (16 * v.g 0)) * Real.sqrt (meVal v.b 0) ^ 3 ≤ (ctx.wsme3_0 : ℝ) / S ∧
  2 * (1 / (16 * v.g 0)) * meVal v.b 0 ^ 2 ≤ (ctx.wme2_0 : ℝ) / S ∧
  2 * (1 / (16 * v.g 0)) * moVal v.b 0 ≤ (ctx.wmo0 : ℝ) / S ∧
  6 * (1 / (16 * v.g 0)) * Real.sqrt (meVal v.b 0) ≤ (ctx.wsme0 : ℝ) / S ∧
  12 * (1 / (16 * v.g 0)) * meVal v.b 0 ≤ (ctx.w12me0 : ℝ) / S ∧
  2 * (4 / (16 * v.g 1)) ≤ (ctx.wt2_1 : ℝ) / S ∧
  2 * (4 / (16 * v.g 1)) * meVal v.b 1 ≤ (ctx.wme1 : ℝ) / S ∧
  2 * (4 / (16 * v.g 1)) * Real.sqrt (meVal v.b 1) ^ 3 ≤ (ctx.wsme3_1 : ℝ) / S ∧
  2 * (4 / (16 * v.g 1)) * meVal v.b 1 ^ 2 ≤ (ctx.wme2_1 : ℝ) / S ∧
  2 * (4 / (16 * v.g 1)) * moVal v.b 1 ≤ (ctx.wmo1 : ℝ) / S ∧
  6 * (4 / (16 * v.g 1)) * Real.sqrt (meVal v.b 1) ≤ (ctx.wsme1 : ℝ) / S ∧
  12 * (4 / (16 * v.g 1)) * meVal v.b 1 ≤ (ctx.w12me1 : ℝ) / S ∧
  (6 / (16 * v.g 2)) * meVal v.b 2 ≤ (ctx.wme2 : ℝ) / S ∧
  (6 / (16 * v.g 2)) * Real.sqrt (meVal v.b 2) ^ 3 ≤ (ctx.wsme3_2 : ℝ) / S ∧
  (6 / (16 * v.g 2)) * meVal v.b 2 ^ 2 ≤ (ctx.wme2_2 : ℝ) / S ∧
  (∀ t : ℝ, ctx.m0_00.Mem t ((-4 * Lo00 v.b - 4 * Lo10 v.b) ^ 2)) ∧
  (∀ t : ℝ, ctx.m0_01.Mem t ((-4 * Lo00 v.b - 4 * Lo10 v.b) * (-4 * Lo11 v.b))) ∧
  (∀ t : ℝ, ctx.m0_11.Mem t ((-4 * Lo11 v.b) ^ 2)) ∧
  (∀ t : ℝ, ctx.m1_00.Mem t ((-2 * Lo00 v.b + 2 * Lo10 v.b) ^ 2)) ∧
  (∀ t : ℝ, ctx.m1_01.Mem t ((-2 * Lo00 v.b + 2 * Lo10 v.b) * (2 * Lo11 v.b))) ∧
  (∀ t : ℝ, ctx.m1_11.Mem t ((2 * Lo11 v.b) ^ 2))

private theorem cdiv_mul_hi {x y : ℝ} {X Y : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (X : ℝ) / S) (hy : y ≤ (Y : ℝ) / S) :
    x * y ≤ ((cdiv (X * Y) S : ℤ) : ℝ) / S := by
  have h1 := mul_le_mul hx hy hy0 (hx0.trans hx)
  have h2 := div_le_div_of_nonneg_right (le_cdiv (X * Y) S S_int_pos) S_real_pos.le
  refine h1.trans (le_trans (le_of_eq ?_) h2)
  push_cast; ring

private theorem int_nn_of_div_S {z : ℤ} (h : (0 : ℝ) ≤ (z : ℝ) / (S : ℝ)) : 0 ≤ z := by
  have hS := S_real_pos
  have : (0 : ℝ) ≤ (z : ℝ) := by
    have := mul_le_mul_of_nonneg_right h hS.le
    rwa [zero_mul, div_mul_cancel₀ _ hS.ne'] at this
  exact_mod_cast this

private theorem cdiv_kmul_hi (k : ℤ) (hk : 0 ≤ k) {x y : ℝ} {X Y : ℤ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ (X : ℝ) / S) (hy : y ≤ (Y : ℝ) / S) :
    (k : ℝ) * x * y ≤ ((cdiv (k * X * Y) S : ℤ) : ℝ) / S := by
  have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkx : (k : ℝ) * x ≤ ((k * X : ℤ) : ℝ) / S := by
    have := mul_le_mul_of_nonneg_left hx hkR
    refine this.trans_eq ?_; push_cast; ring
  exact cdiv_mul_hi (mul_nonneg hkR hx0) hy0 hkx hy

set_option maxHeartbeats 400000 in
theorem mkCompactCtx_sound {kb : Nat} {ctx : CompactCtx} {v : Param}
    (hb : v.b ≤ 11 / 50)
    (hb_step : (kb : ℝ) / 400 ≤ v.b ∧ v.b ≤ ((kb : ℝ) + 1) / 400)
    (hok : mkCompactCtx kb = some ctx) :
    ctx.Valid v := by
  unfold mkCompactCtx at hok
  have hS := S_real_pos
  have hSi := S_int_pos
  rcases peelBindZOpt hok with ⟨bL, hbL_eq, hok⟩
  rcases peelBindZOpt hok with ⟨bR, hbR_eq, hok⟩
  rcases peelBindZOpt hok with ⟨u4L, hu4L_eq, hok⟩
  rcases peelBindZOpt hok with ⟨u4R, hu4R_eq, hok⟩
  rcases peelBindZOpt hok with ⟨u6L, hu6L_eq, hok⟩
  rcases peelBindZOpt hok with ⟨u6R, hu6R_eq, hok⟩
  rcases peelBindZOpt hok with ⟨u32L, hu32L_eq, hok⟩
  rcases peelBindZOpt hok with ⟨u32R, hu32R_eq, hok⟩
  rcases ite_none_some hok with ⟨hu_guard, hok⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, gt_iff_lt, not_lt] at hu_guard
  obtain ⟨⟨hu6R, hu4R⟩, hu32R⟩ := hu_guard
  rcases peelBindZOpt hok with ⟨t1L, ht1L_eq, hok⟩
  rcases peelBindZOpt hok with ⟨t1R, ht1R_eq, hok⟩
  rcases peelBindZOpt hok with ⟨t2L, ht2L_eq, hok⟩
  rcases peelBindZOpt hok with ⟨t2R, ht2R_eq, hok⟩
  rcases peelBindZOpt hok with ⟨r32L, hr32L_eq, hok⟩
  rcases peelBindZOpt hok with ⟨r32R, hr32R_eq, hok⟩
  rcases ite_none_some hok with ⟨ht_guard, hok⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at ht_guard
  obtain ⟨⟨ht1L_pos, ht2L_pos⟩, hr32L_pos⟩ := ht_guard
  obtain ⟨hbL0, hb_mem, hinv0_mem, hinv1_mem, hinv2_mem⟩ :=
    step400_invG_bounds hb_step.1 hb_step.2 hbL_eq hbR_eq
      hu4L_eq hu4R_eq hu6L_eq hu6R_eq hu32L_eq hu32R_eq hu6R hu4R hu32R
      ht1L_eq ht1R_eq ht2L_eq ht2R_eq hr32L_eq hr32R_eq
      ht1L_pos ht2L_pos hr32L_pos
  clear hbL_eq hbR_eq hu4L_eq hu4R_eq hu6L_eq hu6R_eq hu32L_eq hu32R_eq
  clear ht1L_eq ht1R_eq ht2L_eq ht2R_eq hr32L_eq hr32R_eq
  rcases peelBindZOpt hok with ⟨invGR0, hinv0_eq, hok⟩
  rcases peelBindZOpt hok with ⟨invGR1, hinv1_eq, hok⟩
  rcases peelBindZOpt hok with ⟨invGR2, hinv2_eq, hok⟩
  have hg0_hi : 1 / v.g 0 ≤ (invGR0 : ℝ) / S := by rw [← hinv0_eq]; exact hinv0_mem.2
  have hg1_hi : 1 / v.g 1 ≤ (invGR1 : ℝ) / S := by rw [← hinv1_eq]; exact hinv1_mem.2
  have hg2_hi : 1 / v.g 2 ≤ (invGR2 : ℝ) / S := by rw [← hinv2_eq]; exact hinv2_mem.2
  clear hinv0_eq hinv1_eq hinv2_eq hinv0_mem hinv1_mem hinv2_mem
  rcases peelBindZOpt hok with ⟨wtR0, hwtR0_eq, hok⟩
  rcases peelBindZOpt hok with ⟨wtR1, hwtR1_eq, hok⟩
  rcases peelBindZOpt hok with ⟨wtR2, hwtR2_eq, hok⟩
  have hwt_bound : ∀ (w_num invGR wtR : ℤ) {g : ℝ},
      0 ≤ w_num → 0 < g → 1 / g ≤ (invGR : ℝ) / S → cdiv (w_num * invGR) 16 = wtR →
      (w_num : ℝ) / (16 * g) ≤ (wtR : ℝ) / S := by
    intro w_num invGR wtR g hw hg hinv hwt_eq
    rw [← hwt_eq]
    have h1 : (w_num : ℝ) / (16 * g) = ((w_num : ℝ) / 16) * (1 / g) := by ring
    have h2 : ((w_num : ℝ) / 16) * (1 / g) ≤ ((w_num : ℝ) / 16) * ((invGR : ℝ) / S) :=
      mul_le_mul_of_nonneg_left hinv (div_nonneg (by exact_mod_cast hw) (by norm_num))
    have h3 := div_le_div_of_nonneg_right (le_cdiv (w_num * invGR) 16 (by norm_num)) hS.le
    rw [h1]; refine h2.trans (le_trans (le_of_eq ?_) h3); push_cast; ring
  have hwt0 : 1 / (16 * v.g 0) ≤ (wtR0 : ℝ) / S := by
    simpa only [Int.cast_one] using hwt_bound 1 invGR0 wtR0 (by norm_num) (v.g_pos 0) hg0_hi hwtR0_eq
  have hwt1 : 4 / (16 * v.g 1) ≤ (wtR1 : ℝ) / S := by
    simpa only [Int.cast_ofNat] using hwt_bound 4 invGR1 wtR1 (by norm_num) (v.g_pos 1) hg1_hi hwtR1_eq
  have hwt2 : 6 / (16 * v.g 2) ≤ (wtR2 : ℝ) / S := by
    simpa only [Int.cast_ofNat] using hwt_bound 6 invGR2 wtR2 (by norm_num) (v.g_pos 2) hg2_hi hwtR2_eq
  clear hwtR0_eq hwtR1_eq hwtR2_eq
  rcases peelBindZOpt hok with ⟨meR0, hmeR0_eq, hok⟩
  rcases peelBindZOpt hok with ⟨meR1, hmeR1_eq, hok⟩
  rcases peelBindZOpt hok with ⟨meR2, hmeR2_eq, hok⟩
  rcases peelBindZOpt hok with ⟨moR0, hmoR0_eq, hok⟩
  rcases peelBindZOpt hok with ⟨moR1, hmoR1_eq, hok⟩
  obtain ⟨hme0', hme1', hme2', hmo0', hmo1'⟩ := step400_me_mo_bounds hb_mem
  have hme0 : meVal v.b 0 ≤ (meR0 : ℝ) / S := by rwa [hmeR0_eq] at hme0'
  have hme1 : meVal v.b 1 ≤ (meR1 : ℝ) / S := by rwa [hmeR1_eq] at hme1'
  have hme2 : meVal v.b 2 ≤ (meR2 : ℝ) / S := by rwa [hmeR2_eq] at hme2'
  have hmo0 : moVal v.b 0 ≤ (moR0 : ℝ) / S := by rwa [hmoR0_eq] at hmo0'
  have hmo1 : moVal v.b 1 ≤ (moR1 : ℝ) / S := by rwa [hmoR1_eq] at hmo1'
  clear hmeR0_eq hmeR1_eq hmeR2_eq hmoR0_eq hmoR1_eq hme0' hme1' hme2' hmo0' hmo1'
  have hme0_nn : 0 ≤ meVal v.b 0 := by simp [meVal]; linarith only [v.hb0]
  have hme1_nn : 0 ≤ meVal v.b 1 := by simp [meVal]; linarith only [v.hb0]
  have hme2_nn : 0 ≤ meVal v.b 2 := by simp [meVal]; linarith only [v.hb0]
  have hmo0_nn : 0 ≤ moVal v.b 0 := by simp [moVal]; linarith only [hb]
  have hmo1_nn : 0 ≤ moVal v.b 1 := by simp [moVal]; linarith only [hb]
  rcases peelBindZOpt hok with ⟨smeR0, hsmeR0_eq, hok⟩
  rcases peelBindZOpt hok with ⟨smeR1, hsmeR1_eq, hok⟩
  rcases peelBindZOpt hok with ⟨smeR2, hsmeR2_eq, hok⟩
  rcases peelBindZOpt hok with ⟨sm2_0, hsm2_0_eq, hok⟩
  rcases peelBindZOpt hok with ⟨sm2_1, hsm2_1_eq, hok⟩
  have hsme0 : Real.sqrt (meVal v.b 0) ≤ (smeR0 : ℝ) / S := by
    rw [← hsmeR0_eq]; exact isqrtHi_sound (int_nn_of_div_S (hme0_nn.trans hme0)) hme0
  have hsme1 : Real.sqrt (meVal v.b 1) ≤ (smeR1 : ℝ) / S := by
    rw [← hsmeR1_eq]; exact isqrtHi_sound (int_nn_of_div_S (hme1_nn.trans hme1)) hme1
  have hsme2 : Real.sqrt (meVal v.b 2) ≤ (smeR2 : ℝ) / S := by
    rw [← hsmeR2_eq]; exact isqrtHi_sound (int_nn_of_div_S (hme2_nn.trans hme2)) hme2
  have hsm2_0 : Real.sqrt (meVal v.b 0 + moVal v.b 0) ≤ (sm2_0 : ℝ) / S := by
    rw [← hsm2_0_eq]
    have hsum : meVal v.b 0 + moVal v.b 0 ≤ ((meR0 + moR0 : ℤ) : ℝ) / S := by
      push_cast; rw [add_div]; linarith only [hme0, hmo0]
    exact isqrtHi_sound (int_nn_of_div_S ((add_nonneg hme0_nn hmo0_nn).trans hsum)) hsum
  have hsm2_1 : Real.sqrt (meVal v.b 1 + moVal v.b 1) ≤ (sm2_1 : ℝ) / S := by
    rw [← hsm2_1_eq]
    have hsum : meVal v.b 1 + moVal v.b 1 ≤ ((meR1 + moR1 : ℤ) : ℝ) / S := by
      push_cast; rw [add_div]; linarith only [hme1, hmo1]
    exact isqrtHi_sound (int_nn_of_div_S ((add_nonneg hme1_nn hmo1_nn).trans hsum)) hsum
  clear hsmeR0_eq hsmeR1_eq hsmeR2_eq hsm2_0_eq hsm2_1_eq
  rcases peelBindZOpt hok with ⟨XR0, hXR0_eq, hok⟩
  rcases peelBindZOpt hok with ⟨XR1, hXR1_eq, hok⟩
  rcases peelBindZOpt hok with ⟨XR2, hXR2_eq, hok⟩
  rcases ite_none_some hok with ⟨hX_guard, hok⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, gt_iff_lt, not_le, not_lt] at hX_guard
  obtain ⟨⟨⟨⟨hXR0_pos, hXR1_pos⟩, hXR2_pos⟩, hXR1_le⟩, hXR2_le⟩ := hX_guard
  have hX0 : Real.sqrt (meVal v.b 0 + moVal v.b 0) / v.g 0 ≤ (XR0 : ℝ) / S := by
    rw [← hXR0_eq, div_eq_mul_one_div]
    exact cdiv_mul_hi (Real.sqrt_nonneg _) (div_nonneg zero_le_one (v.g_pos 0).le) hsm2_0 hg0_hi
  have hX1 : Real.sqrt (meVal v.b 1 + moVal v.b 1) / v.g 1 ≤ (XR1 : ℝ) / S := by
    rw [← hXR1_eq, div_eq_mul_one_div]
    exact cdiv_mul_hi (Real.sqrt_nonneg _) (div_nonneg zero_le_one (v.g_pos 1).le) hsm2_1 hg1_hi
  have hX2 : Real.sqrt (meVal v.b 2) / v.g 2 ≤ (XR2 : ℝ) / S := by
    rw [← hXR2_eq, div_eq_mul_one_div]
    exact cdiv_mul_hi (Real.sqrt_nonneg _) (div_nonneg zero_le_one (v.g_pos 2).le) hsme2 hg2_hi
  clear hXR0_eq hXR1_eq hXR2_eq
  rcases peelBindZOpt hok with ⟨Lo00_L, hLo00_L_eq, hok⟩
  rcases peelBindZOpt hok with ⟨Lo00_R, hLo00_R_eq, hok⟩
  rcases ite_none_some hok with ⟨hLo00_le, hok⟩
  have hLo00_pos : 0 < Lo00_L := not_le.mp hLo00_le
  rcases peelBindZOpt hok with ⟨Lo10_L, hLo10_L_eq, hok⟩
  rcases peelBindZOpt hok with ⟨Lo10_R, hLo10_R_eq, hok⟩
  rcases peelBindZOpt hok with ⟨Lo11_L, hLo11_L_eq, hok⟩
  rcases peelBindZOpt hok with ⟨Lo11_R, hLo11_R_eq, hok⟩
  obtain ⟨hv00_mem, hv01_mem, hv10_mem, hv11_mem⟩ :=
    oddGram_iv_bounds v.hb0 hb hbL0 hb_mem
      hLo00_L_eq hLo00_R_eq hLo00_pos hLo10_L_eq hLo10_R_eq hLo11_L_eq hLo11_R_eq
  clear hLo00_L_eq hLo00_R_eq hLo10_L_eq hLo10_R_eq hLo11_L_eq hLo11_R_eq
  rcases peelBindIvOpt hok with ⟨v0_0a, v0_0b, hv0_0_eq, hok⟩
  rcases peelBindIvOpt hok with ⟨v0_1a, v0_1b, hv0_1_eq, hok⟩
  rcases peelBindIvOpt hok with ⟨v1_0a, v1_0b, hv1_0_eq, hok⟩
  rcases peelBindIvOpt hok with ⟨v1_1a, v1_1b, hv1_1_eq, hok⟩
  rw [hv0_0_eq] at hv00_mem
  rw [hv0_1_eq] at hv01_mem
  rw [hv1_0_eq] at hv10_mem
  rw [hv1_1_eq] at hv11_mem
  clear hv0_0_eq hv0_1_eq hv1_0_eq hv1_1_eq
  rcases peelBindZOpt hok with ⟨sme3_0, hsme3_0_eq, hok⟩
  rcases peelBindZOpt hok with ⟨me2_0, hme2_0_eq, hok⟩
  rcases peelBindZOpt hok with ⟨sme3_1, hsme3_1_eq, hok⟩
  rcases peelBindZOpt hok with ⟨me2_1, hme2_1_eq, hok⟩
  rcases peelBindZOpt hok with ⟨sme3_2, hsme3_2_eq, hok⟩
  rcases peelBindZOpt hok with ⟨me2_2, hme2_2_eq, hok⟩
  rcases peelBindAOpt hok with ⟨b_iv, hb_iv_eq, hok⟩
  injection hok with hctx_eq
  have hcube : ∀ {s : ℝ} {sm sm3 : ℤ}, 0 ≤ s → s ≤ (sm : ℝ) / S →
      cdiv (cdiv (sm * sm) S * sm) S = sm3 → s ^ 3 ≤ (sm3 : ℝ) / S := by
    intro s sm sm3 hs0 hs heq
    rw [← heq, show s ^ 3 = s * s * s by ring]
    exact cdiv_mul_hi (mul_nonneg hs0 hs0) hs0 (cdiv_mul_hi hs0 hs0 hs hs) hs
  have hsq_hi : ∀ {m : ℝ} {mR m2R : ℤ}, 0 ≤ m → m ≤ (mR : ℝ) / S →
      cdiv (mR * mR) S = m2R → m ^ 2 ≤ (m2R : ℝ) / S := by
    intro m mR m2R hm0 hm heq
    rw [← heq, _root_.sq]; exact cdiv_mul_hi hm0 hm0 hm hm
  have hsme3_0_hi := hcube (Real.sqrt_nonneg _) hsme0 hsme3_0_eq
  have hme2_0_hi := hsq_hi hme0_nn hme0 hme2_0_eq
  have hsme3_1_hi := hcube (Real.sqrt_nonneg _) hsme1 hsme3_1_eq
  have hme2_1_hi := hsq_hi hme1_nn hme1 hme2_1_eq
  have hsme3_2_hi := hcube (Real.sqrt_nonneg _) hsme2 hsme3_2_eq
  have hme2_2_hi := hsq_hi hme2_nn hme2 hme2_2_eq
  clear hsme3_0_eq hme2_0_eq hsme3_1_eq hme2_1_eq hsme3_2_eq hme2_2_eq
  have hwt0_nn : 0 ≤ 1 / (16 * v.g 0) := div_nonneg zero_le_one (mul_nonneg (by norm_num) (v.g_pos 0).le)
  have hwt1_nn : 0 ≤ 4 / (16 * v.g 1) := div_nonneg (by norm_num) (mul_nonneg (by norm_num) (v.g_pos 1).le)
  have hwt2_nn : 0 ≤ 6 / (16 * v.g 2) := div_nonneg (by norm_num) (mul_nonneg (by norm_num) (v.g_pos 2).le)
  have hb_iv_mem : ∀ t : ℝ, b_iv.Mem t v.b := fun t ↦ by rw [← hb_iv_eq]; exact mem_iaIv hb_mem
  rw [← hctx_eq]
  refine ⟨hbL0, hb_mem, hb_iv_mem,
    fun t ↦ mem_subA (by simpa using IAff.mem_const 1 t) (hb_iv_mem t),
    hg0_hi, hg1_hi, hg2_hi,
    hXR0_pos, hXR1_pos, hXR2_pos, hXR1_le, hXR2_le, hX0, hX1, hX2,
    by have := mul_le_mul_of_nonneg_left hwt0 zero_le_two; refine this.trans_eq ?_; push_cast; ring,
    cdiv_kmul_hi 2 (by norm_num) hwt0_nn hme0_nn hwt0 hme0,
    cdiv_kmul_hi 2 (by norm_num) hwt0_nn (pow_nonneg (Real.sqrt_nonneg _) 3) hwt0 hsme3_0_hi,
    cdiv_kmul_hi 2 (by norm_num) hwt0_nn (sq_nonneg _) hwt0 hme2_0_hi,
    cdiv_kmul_hi 2 (by norm_num) hwt0_nn hmo0_nn hwt0 hmo0,
    cdiv_kmul_hi 6 (by norm_num) hwt0_nn (Real.sqrt_nonneg _) hwt0 hsme0,
    cdiv_kmul_hi 12 (by norm_num) hwt0_nn hme0_nn hwt0 hme0,
    by have := mul_le_mul_of_nonneg_left hwt1 zero_le_two; refine this.trans_eq ?_; push_cast; ring,
    cdiv_kmul_hi 2 (by norm_num) hwt1_nn hme1_nn hwt1 hme1,
    cdiv_kmul_hi 2 (by norm_num) hwt1_nn (pow_nonneg (Real.sqrt_nonneg _) 3) hwt1 hsme3_1_hi,
    cdiv_kmul_hi 2 (by norm_num) hwt1_nn (sq_nonneg _) hwt1 hme2_1_hi,
    cdiv_kmul_hi 2 (by norm_num) hwt1_nn hmo1_nn hwt1 hmo1,
    cdiv_kmul_hi 6 (by norm_num) hwt1_nn (Real.sqrt_nonneg _) hwt1 hsme1,
    cdiv_kmul_hi 12 (by norm_num) hwt1_nn hme1_nn hwt1 hme1,
    cdiv_mul_hi hwt2_nn hme2_nn hwt2 hme2,
    cdiv_mul_hi hwt2_nn (pow_nonneg (Real.sqrt_nonneg _) 3) hwt2 hsme3_2_hi,
    cdiv_mul_hi hwt2_nn (sq_nonneg _) hwt2 hme2_2_hi,
    fun t ↦ mem_iaIv (ivSq_mem hv00_mem),
    fun t ↦ mem_iaIv (ivMul_mem hv00_mem hv01_mem),
    fun t ↦ mem_iaIv (ivSq_mem hv01_mem),
    fun t ↦ mem_iaIv (ivSq_mem hv10_mem),
    fun t ↦ mem_iaIv (ivMul_mem hv10_mem hv11_mem),
    fun t ↦ mem_iaIv (ivSq_mem hv11_mem)⟩

/-! ### 6. Quartic pair/midpoint majorants, leaf & recursive slice verifiers -/

private theorem pair_quartic_majorant
    {wt e o g phi_p phi_m ak bk C2 A B C invG me_c sme_val mo_val
      wt2 wme wsme3 wme2 wmo wsme w12me r Q : ℝ}
    (hwt_nn : 0 ≤ wt) (hg : 0 < g) (hinvG : 1 / g ≤ invG)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hQ_nn : 0 ≤ Q)
    (hak : ak ≤ A) (hbk : |bk| ≤ B) (_hC2_0 : 0 ≤ C2) (hC2 : C2 ≤ C)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hpp : phi_p ≤ ak + bk * ((e + o) / g) + C2 * ((e + o) / g) ^ 2)
    (hpm : phi_m ≤ ak + bk * ((e - o) / g) + C2 * ((e - o) / g) ^ 2)
    (he2' : e ^ 2 ≤ me_c * r ^ 2) (_hme_c_nn : 0 ≤ me_c)
    (he_abs : |e| ≤ sme_val * r) (_hsme_nn : 0 ≤ sme_val)
    (ho2_le : o ^ 2 ≤ mo_val * (1 - r ^ 2)) (_hmo_nn : 0 ≤ mo_val)
    (ho2_eq : o ^ 2 = (1 - r ^ 2) * Q)
    (h_wt2 : 2 * wt ≤ wt2)
    (h_wme : 2 * wt * me_c ≤ wme)
    (h_wsme3 : 2 * wt * sme_val ^ 3 ≤ wsme3)
    (h_wme2 : 2 * wt * me_c ^ 2 ≤ wme2)
    (h_wmo : 2 * wt * mo_val ≤ wmo)
    (h_wsme : 6 * wt * sme_val ≤ wsme)
    (h_w12me : 12 * wt * me_c ≤ w12me) :
    wt * ((e + o) ^ 2 * phi_p + (e - o) ^ 2 * phi_m) ≤
      (A * wme) * r ^ 2 + ((B * invG) * wsme3) * r ^ 3 + ((C * invG * invG) * wme2) * r ^ 4 +
      (1 - r ^ 2) * Q * ((A * wt2 + (C * invG * invG) * wmo) +
        ((B * invG) * wsme) * r +
        ((C * invG * invG) * w12me - (C * invG * invG) * wmo) * r ^ 2) := by
  have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr0, hr1]
  have hinvG_nn : 0 ≤ invG := le_trans (div_nonneg zero_le_one hg.le) hinvG
  have hstep1 : (e + o) ^ 2 * phi_p + (e - o) ^ 2 * phi_m ≤
      2 * ak * (e ^ 2 + o ^ 2) + 2 * (bk / g) * (e * (e ^ 2 + 3 * o ^ 2)) +
      2 * (C2 / g ^ 2) * (e ^ 4 + 6 * e ^ 2 * o ^ 2 + o ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_left hpp (sq_nonneg (e + o))
    have h2 := mul_le_mul_of_nonneg_left hpm (sq_nonneg (e - o))
    have hid : (e + o) ^ 2 * (ak + bk * ((e + o) / g) + C2 * ((e + o) / g) ^ 2) +
        (e - o) ^ 2 * (ak + bk * ((e - o) / g) + C2 * ((e - o) / g) ^ 2) =
        2 * ak * (e ^ 2 + o ^ 2) + 2 * (bk / g) * (e * (e ^ 2 + 3 * o ^ 2)) +
        2 * (C2 / g ^ 2) * (e ^ 4 + 6 * e ^ 2 * o ^ 2 + o ^ 4) := by
      field_simp [hg.ne']; ring
    linarith only [h1, h2, hid]
  have he_abs3 : |e| * e ^ 2 ≤ sme_val ^ 3 * r ^ 3 := by
    have hsq_abs : e ^ 2 = |e| ^ 2 := (sq_abs e).symm
    rw [hsq_abs]
    have hcube : |e| * |e| ^ 2 = |e| ^ 3 := by ring
    have hr_cube : sme_val ^ 3 * r ^ 3 = (sme_val * r) ^ 3 := by ring
    rw [hcube, hr_cube]
    exact pow_le_pow_left₀ (abs_nonneg e) he_abs 3
  have he4 : e ^ 4 ≤ me_c ^ 2 * r ^ 4 := by
    have h1 : e ^ 4 = (e ^ 2) ^ 2 := by ring
    have h2 : me_c ^ 2 * r ^ 4 = (me_c * r ^ 2) ^ 2 := by ring
    rw [h1, h2]; exact pow_le_pow_left₀ (sq_nonneg e) he2' 2
  have ho4 : o ^ 4 ≤ mo_val * (1 - r ^ 2) ^ 2 * Q := by
    calc o ^ 4 = o ^ 2 * o ^ 2 := by ring
      _ ≤ (mo_val * (1 - r ^ 2)) * o ^ 2 := mul_le_mul_of_nonneg_right ho2_le (sq_nonneg o)
      _ = mo_val * (1 - r ^ 2) ^ 2 * Q := by rw [ho2_eq]; ring
  have hBg : |bk| / g ≤ B * invG := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hbk hinvG (div_nonneg zero_le_one hg.le) hB0
  have hCg2 : C2 / g ^ 2 ≤ C * invG * invG := by
    have hg2 : 1 / g ^ 2 ≤ invG * invG := by
      have h1 : 1 / g ^ 2 = (1 / g) * (1 / g) := by ring
      rw [h1]; exact mul_le_mul hinvG hinvG (div_nonneg zero_le_one hg.le) hinvG_nn
    rw [div_eq_mul_one_div, mul_assoc C invG invG]
    exact mul_le_mul hC2 hg2 (div_nonneg zero_le_one (sq_nonneg g)) hC0
  -- Bound each of the three pieces after multiplying by `wt`:
  have hT1 : wt * (2 * ak * (e ^ 2 + o ^ 2)) ≤
      (A * wme) * r ^ 2 + (1 - r ^ 2) * Q * (A * wt2) := by
    have ha1 : 2 * wt * ak * (e ^ 2 + o ^ 2) ≤ 2 * wt * A * (e ^ 2 + o ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hak (mul_nonneg zero_le_two hwt_nn))
        (add_nonneg (sq_nonneg e) (sq_nonneg o))
    have ha2 : (2 * wt * me_c) * A * r ^ 2 ≤ wme * A * r ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_wme hA0) (sq_nonneg r)
    have ha3 : (2 * wt) * A * ((1 - r ^ 2) * Q) ≤ wt2 * A * ((1 - r ^ 2) * Q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_wt2 hA0) (mul_nonneg h1r2_nn hQ_nn)
    have ha_e : (2 * wt * A) * e ^ 2 ≤ (2 * wt * me_c) * A * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left he2' (mul_nonneg (mul_nonneg zero_le_two hwt_nn) hA0)
      linarith only [this, show (2 * wt * A) * (me_c * r ^ 2) = (2 * wt * me_c) * A * r ^ 2 by ring]
    rw [show wt * (2 * ak * (e ^ 2 + o ^ 2)) = 2 * wt * ak * (e ^ 2 + o ^ 2) by ring]
    refine ha1.trans ?_
    rw [ho2_eq]
    linarith only [ha_e, ha2, ha3,
      show 2 * wt * A * (e ^ 2 + (1 - r ^ 2) * Q) = (2 * wt * A) * e ^ 2 + (2 * wt) * A * ((1 - r ^ 2) * Q) by ring,
      show wme * A * r ^ 2 + wt2 * A * ((1 - r ^ 2) * Q) = (A * wme) * r ^ 2 + (1 - r ^ 2) * Q * (A * wt2) by ring]
  have hT2 : wt * (2 * (bk / g) * (e * (e ^ 2 + 3 * o ^ 2))) ≤
      ((B * invG) * wsme3) * r ^ 3 + (1 - r ^ 2) * Q * (((B * invG) * wsme) * r) := by
    have h1 : (bk / g) * (e * (e ^ 2 + 3 * o ^ 2)) ≤ (B * invG) * (|e| * (e ^ 2 + 3 * o ^ 2)) := by
      have habs1 : (bk / g) * (e * (e ^ 2 + 3 * o ^ 2)) ≤ |(bk / g) * (e * (e ^ 2 + 3 * o ^ 2))| := le_abs_self _
      have habs2 : |(bk / g) * (e * (e ^ 2 + 3 * o ^ 2))| = (|bk| / g) * (|e| * (e ^ 2 + 3 * o ^ 2)) := by
        rw [abs_mul, abs_div, abs_of_pos hg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ e ^ 2 + 3 * o ^ 2)]
      rw [habs2] at habs1
      exact habs1.trans (mul_le_mul_of_nonneg_right hBg (mul_nonneg (abs_nonneg e) (by positivity)))
    have hBG_nn : 0 ≤ B * invG := mul_nonneg hB0 hinvG_nn
    have h2 : |e| * (e ^ 2 + 3 * o ^ 2) ≤ sme_val ^ 3 * r ^ 3 + 3 * sme_val * r * ((1 - r ^ 2) * Q) := by
      have ho_part : |e| * (3 * o ^ 2) ≤ 3 * sme_val * r * ((1 - r ^ 2) * Q) := by
        rw [ho2_eq]
        have := mul_le_mul_of_nonneg_right he_abs (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg h1r2_nn hQ_nn))
        linarith only [this, show (sme_val * r) * (3 * ((1 - r ^ 2) * Q)) = 3 * sme_val * r * ((1 - r ^ 2) * Q) by ring]
      linarith only [he_abs3, ho_part, show |e| * (e ^ 2 + 3 * o ^ 2) = |e| * e ^ 2 + |e| * (3 * o ^ 2) by ring]
    have hm1 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hBG_nn)) (mul_nonneg zero_le_two hwt_nn)
    have hc1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_wsme3 hBG_nn) (pow_nonneg hr0 3)
    have hc2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_wsme hBG_nn) (mul_nonneg hr0 (mul_nonneg h1r2_nn hQ_nn))
    linarith only [hm1, hc1, hc2,
      show wt * (2 * (bk / g) * (e * (e ^ 2 + 3 * o ^ 2))) = (2 * wt) * ((bk / g) * (e * (e ^ 2 + 3 * o ^ 2))) by ring,
      show (2 * wt) * ((B * invG) * (sme_val ^ 3 * r ^ 3 + 3 * sme_val * r * ((1 - r ^ 2) * Q))) =
        (B * invG) * (2 * wt * sme_val ^ 3) * r ^ 3 + (B * invG) * (6 * wt * sme_val) * (r * ((1 - r ^ 2) * Q)) by ring,
      show (B * invG) * wsme * (r * ((1 - r ^ 2) * Q)) = (1 - r ^ 2) * Q * (((B * invG) * wsme) * r) by ring]
  have hT3 : wt * (2 * (C2 / g ^ 2) * (e ^ 4 + 6 * e ^ 2 * o ^ 2 + o ^ 4)) ≤
      ((C * invG * invG) * wme2) * r ^ 4 +
      (1 - r ^ 2) * Q * (((C * invG * invG) * w12me) * r ^ 2 + ((C * invG * invG) * wmo) * (1 - r ^ 2)) := by
    have hCG_nn : 0 ≤ C * invG * invG := mul_nonneg (mul_nonneg hC0 hinvG_nn) hinvG_nn
    have h1 : (C2 / g ^ 2) * (e ^ 4 + 6 * e ^ 2 * o ^ 2 + o ^ 4) ≤
        (C * invG * invG) * (me_c ^ 2 * r ^ 4 + 6 * me_c * r ^ 2 * ((1 - r ^ 2) * Q) + mo_val * (1 - r ^ 2) ^ 2 * Q) := by
      have hmid : 6 * e ^ 2 * o ^ 2 ≤ 6 * me_c * r ^ 2 * ((1 - r ^ 2) * Q) := by
        rw [ho2_eq]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he2' (by norm_num : (0 : ℝ) ≤ 6))
          (mul_nonneg h1r2_nn hQ_nn)
        linarith only [this, show 6 * (me_c * r ^ 2) * ((1 - r ^ 2) * Q) = 6 * me_c * r ^ 2 * ((1 - r ^ 2) * Q) by ring]
      exact (mul_le_mul_of_nonneg_right hCg2 (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [he4, hmid, ho4]) hCG_nn)
    have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hwt_nn)
    have hc1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_wme2 hCG_nn) (pow_nonneg hr0 4)
    have hc2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_w12me hCG_nn)
      (mul_nonneg (sq_nonneg r) (mul_nonneg h1r2_nn hQ_nn))
    have hc3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_wmo hCG_nn)
      (mul_nonneg (sq_nonneg (1 - r ^ 2)) hQ_nn)
    linarith only [hm1, hc1, hc2, hc3,
      show wt * (2 * (C2 / g ^ 2) * (e ^ 4 + 6 * e ^ 2 * o ^ 2 + o ^ 4)) =
        (2 * wt) * ((C2 / g ^ 2) * (e ^ 4 + 6 * e ^ 2 * o ^ 2 + o ^ 4)) by ring,
      show (2 * wt) * ((C * invG * invG) * (me_c ^ 2 * r ^ 4 + 6 * me_c * r ^ 2 * ((1 - r ^ 2) * Q) + mo_val * (1 - r ^ 2) ^ 2 * Q)) =
        (C * invG * invG) * (2 * wt * me_c ^ 2) * r ^ 4 +
        (C * invG * invG) * (12 * wt * me_c) * (r ^ 2 * ((1 - r ^ 2) * Q)) +
        (C * invG * invG) * (2 * wt * mo_val) * ((1 - r ^ 2) ^ 2 * Q) by ring,
      show (C * invG * invG) * w12me * (r ^ 2 * ((1 - r ^ 2) * Q)) +
        (C * invG * invG) * wmo * ((1 - r ^ 2) ^ 2 * Q) =
        (1 - r ^ 2) * Q * (((C * invG * invG) * w12me) * r ^ 2 + ((C * invG * invG) * wmo) * (1 - r ^ 2)) by ring]
  have hwt_step := mul_le_mul_of_nonneg_left hstep1 hwt_nn
  linarith only [hwt_step, hT1, hT2, hT3,
    show wt * (2 * ak * (e ^ 2 + o ^ 2) + 2 * (bk / g) * (e * (e ^ 2 + 3 * o ^ 2)) +
      2 * (C2 / g ^ 2) * (e ^ 4 + 6 * e ^ 2 * o ^ 2 + o ^ 4)) =
      wt * (2 * ak * (e ^ 2 + o ^ 2)) + wt * (2 * (bk / g) * (e * (e ^ 2 + 3 * o ^ 2))) +
      wt * (2 * (C2 / g ^ 2) * (e ^ 4 + 6 * e ^ 2 * o ^ 2 + o ^ 4)) by ring,
    show (1 - r ^ 2) * Q * (A * wt2) + (1 - r ^ 2) * Q * (((B * invG) * wsme) * r) +
      (1 - r ^ 2) * Q * (((C * invG * invG) * w12me) * r ^ 2 + ((C * invG * invG) * wmo) * (1 - r ^ 2)) =
      (1 - r ^ 2) * Q * ((A * wt2 + (C * invG * invG) * wmo) +
        ((B * invG) * wsme) * r +
        ((C * invG * invG) * w12me - (C * invG * invG) * wmo) * r ^ 2) by ring]

private theorem mid_quartic_majorant
    {wt e g phi2 ak bk C2 A B C invG me_c sme_val wme wsme3 wme2 r : ℝ}
    (hwt_nn : 0 ≤ wt) (hg : 0 < g) (hinvG : 1 / g ≤ invG) (hr0 : 0 ≤ r)
    (hak : ak ≤ A) (hbk : |bk| ≤ B) (_hC2_0 : 0 ≤ C2) (hC2 : C2 ≤ C)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hp2 : phi2 ≤ ak + bk * (e / g) + C2 * (e / g) ^ 2)
    (he2 : e ^ 2 ≤ me_c * r ^ 2) (he_abs : |e| ≤ sme_val * r)
    (h_wme : wt * me_c ≤ wme)
    (h_wsme3 : wt * sme_val ^ 3 ≤ wsme3)
    (h_wme2 : wt * me_c ^ 2 ≤ wme2) :
    wt * (e ^ 2 * phi2) ≤
      (A * wme) * r ^ 2 + ((B * invG) * wsme3) * r ^ 3 + ((C * invG * invG) * wme2) * r ^ 4 := by
  have hinvG_nn : 0 ≤ invG := le_trans (div_nonneg zero_le_one hg.le) hinvG
  have hstep1 : e ^ 2 * phi2 ≤ ak * e ^ 2 + (bk / g) * e ^ 3 + (C2 / g ^ 2) * e ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hp2 (sq_nonneg e)
    have hid : e ^ 2 * (ak + bk * (e / g) + C2 * (e / g) ^ 2) =
        ak * e ^ 2 + (bk / g) * e ^ 3 + (C2 / g ^ 2) * e ^ 4 := by
      field_simp [hg.ne']
    linarith only [h1, hid]
  have hT1 : wt * (ak * e ^ 2) ≤ (A * wme) * r ^ 2 := by
    have h1 : wt * (ak * e ^ 2) ≤ wt * (A * (me_c * r ^ 2)) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hak (sq_nonneg e)).trans (mul_le_mul_of_nonneg_left he2 hA0)) hwt_nn
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_wme hA0) (sq_nonneg r)
    linarith only [h1, h2, show wt * (A * (me_c * r ^ 2)) = A * (wt * me_c) * r ^ 2 by ring]
  have hT2 : wt * ((bk / g) * e ^ 3) ≤ ((B * invG) * wsme3) * r ^ 3 := by
    have hBg : |bk| / g ≤ B * invG := by
      rw [div_eq_mul_one_div]; exact mul_le_mul hbk hinvG (div_nonneg zero_le_one hg.le) hB0
    have he3 : |e| ^ 3 ≤ sme_val ^ 3 * r ^ 3 := by
      rw [show sme_val ^ 3 * r ^ 3 = (sme_val * r) ^ 3 by ring]
      exact pow_le_pow_left₀ (abs_nonneg e) he_abs 3
    have h1 : (bk / g) * e ^ 3 ≤ (B * invG) * (sme_val ^ 3 * r ^ 3) := by
      have ha1 : (bk / g) * e ^ 3 ≤ |(bk / g) * e ^ 3| := le_abs_self _
      have ha2 : |(bk / g) * e ^ 3| = (|bk| / g) * |e| ^ 3 := by
        rw [abs_mul, abs_div, abs_of_pos hg, abs_pow]
      rw [ha2] at ha1
      exact ha1.trans (mul_le_mul hBg he3 (pow_nonneg (abs_nonneg e) 3) (mul_nonneg hB0 hinvG_nn))
    have h2 := mul_le_mul_of_nonneg_left h1 hwt_nn
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_wsme3 (mul_nonneg hB0 hinvG_nn)) (pow_nonneg hr0 3)
    linarith only [h2, h3, show wt * ((B * invG) * (sme_val ^ 3 * r ^ 3)) = (B * invG) * (wt * sme_val ^ 3) * r ^ 3 by ring]
  have hT3 : wt * ((C2 / g ^ 2) * e ^ 4) ≤ ((C * invG * invG) * wme2) * r ^ 4 := by
    have hCg2 : C2 / g ^ 2 ≤ C * invG * invG := by
      have hg2 : 1 / g ^ 2 ≤ invG * invG := by
        rw [show 1 / g ^ 2 = (1 / g) * (1 / g) by ring]
        exact mul_le_mul hinvG hinvG (div_nonneg zero_le_one hg.le) hinvG_nn
      rw [div_eq_mul_one_div, mul_assoc C invG invG]
      exact mul_le_mul hC2 hg2 (div_nonneg zero_le_one (sq_nonneg g)) hC0
    have he4 : e ^ 4 ≤ me_c ^ 2 * r ^ 4 := by
      rw [show e ^ 4 = (e ^ 2) ^ 2 by ring, show me_c ^ 2 * r ^ 4 = (me_c * r ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg e) he2 2
    have hCG_nn : 0 ≤ C * invG * invG := mul_nonneg (mul_nonneg hC0 hinvG_nn) hinvG_nn
    have h1 := mul_le_mul hCg2 he4 (by positivity) hCG_nn
    have h2 := mul_le_mul_of_nonneg_left h1 hwt_nn
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_wme2 hCG_nn) (pow_nonneg hr0 4)
    linarith only [h2, h3, show wt * ((C * invG * invG) * (me_c ^ 2 * r ^ 4)) = (C * invG * invG) * (wt * me_c ^ 2) * r ^ 4 by ring]
  have hwt_step := mul_le_mul_of_nonneg_left hstep1 hwt_nn
  linarith only [hwt_step, hT1, hT2, hT3,
    show wt * (ak * e ^ 2 + (bk / g) * e ^ 3 + (C2 / g ^ 2) * e ^ 4) =
      wt * (ak * e ^ 2) + wt * ((bk / g) * e ^ 3) + wt * ((C2 / g ^ 2) * e ^ 4) by ring]

def assembleEntry (F0_0 F0_1 F0_2 F1_0 F1_1 F1_2 m0 m1 : IAff) : Poly4 :=
  let q0 := addA (mulA F0_0 m0) (mulA F1_0 m1)
  let q1 := addA (mulA F0_1 m0) (mulA F1_1 m1)
  let q2 := addA (mulA F0_2 m0) (mulA F1_2 m1)
  ⟨q0, q1, subA q2 q0, negA q1, negA q2⟩

def addEven (P : Poly4) (E2 E3 E4 : IAff) : Poly4 :=
  ⟨P.c0, P.c1, addA P.c2 E2, addA P.c3 E3, addA P.c4 E4⟩

def subFromRhs (rhs : IAff) (P : Poly4) : Poly4 :=
  ⟨subA rhs P.c0, negA P.c1, negA P.c2, negA P.c3, negA P.c4⟩

def checkCompactLeaf (ctx : CompactCtx) (cL cR : ℤ) : Bool :=
  if S - cdiv (ctx.bR * cdiv (cR * ctx.XR0) S) S ≤ 0 then false
  else
    bindA ⟨cL, cR - cL, 0⟩ fun cA =>
    bindA (sqA cA) fun c2A =>
    bindA (addA (IAff.const 1) (mulA ctx.b_iv c2A)) fun denA =>
    if denA.lo ≤ 0 then false
    else
      bindOptBool (log1pDivBWide c2A ctx.b_iv ctx.bR) fun ld =>
      bindA (scaleA ld 1 2) fun hld =>
      bindOptBool (secantCoeffs cA ctx.b_iv ctx.one_sub_b hld ctx.bR cL ctx.XR0) fun s0 =>
      bindOptBool (secantCoeffs cA ctx.b_iv ctx.one_sub_b hld ctx.bR cL ctx.XR1) fun s1 =>
      bindOptBool (secantCoeffs cA ctx.b_iv ctx.one_sub_b hld ctx.bR cL ctx.XR2) fun s2 =>
      let Ah0 := s0.1; let Bh0 := s0.2.1; let Ch0 := s0.2.2
      let Ah1 := s1.1; let Bh1 := s1.2.1; let Ch1 := s1.2.2
      let Ah2 := s2.1; let Bh2 := s2.2.1; let Ch2 := s2.2.2
      bindA (scaleA Bh0 ctx.invGR0 S) fun Bg0 =>
      bindA (scaleA (scaleA Ch0 ctx.invGR0 S) ctx.invGR0 S) fun Cg20 =>
      bindA (scaleA Bh1 ctx.invGR1 S) fun Bg1 =>
      bindA (scaleA (scaleA Ch1 ctx.invGR1 S) ctx.invGR1 S) fun Cg21 =>
      bindA (scaleA Bh2 ctx.invGR2 S) fun Bg2 =>
      bindA (scaleA (scaleA Ch2 ctx.invGR2 S) ctx.invGR2 S) fun Cg22 =>
      bindA (addA (addA (scaleA Ah0 ctx.wme0 S) (scaleA Ah1 ctx.wme1 S)) (scaleA Ah2 ctx.wme2 S)) fun E2 =>
      bindA (addA (addA (scaleA Bg0 ctx.wsme3_0 S) (scaleA Bg1 ctx.wsme3_1 S)) (scaleA Bg2 ctx.wsme3_2 S)) fun E3 =>
      bindA (addA (addA (scaleA Cg20 ctx.wme2_0 S) (scaleA Cg21 ctx.wme2_1 S)) (scaleA Cg22 ctx.wme2_2 S)) fun E4 =>
      bindA (scaleA Ah0 ctx.wt2_0 S) fun t2A0 =>
      bindA (scaleA Cg20 ctx.wmo0 S) fun tCmo0 =>
      bindA (addA t2A0 tCmo0) fun F0_0 =>
      bindA (scaleA Bg0 ctx.wsme0 S) fun F0_1 =>
      bindA (subA (scaleA Cg20 ctx.w12me0 S) tCmo0) fun F0_2 =>
      bindA (scaleA Ah1 ctx.wt2_1 S) fun t2A1 =>
      bindA (scaleA Cg21 ctx.wmo1 S) fun tCmo1 =>
      bindA (addA t2A1 tCmo1) fun F1_0 =>
      bindA (scaleA Bg1 ctx.wsme1 S) fun F1_1 =>
      bindA (subA (scaleA Cg21 ctx.w12me1 S) tCmo1) fun F1_2 =>
      let P00 := addEven (assembleEntry F0_0 F0_1 F0_2 F1_0 F1_1 F1_2 ctx.m0_00 ctx.m1_00) E2 E3 E4
      let P01 := assembleEntry F0_0 F0_1 F0_2 F1_0 F1_1 F1_2 ctx.m0_01 ctx.m1_01
      let P11 := addEven (assembleEntry F0_0 F0_1 F0_2 F1_0 F1_1 F1_2 ctx.m0_11 ctx.m1_11) E2 E3 E4
      bindA (divA (addA (IAff.const 1) c2A) denA) fun rhs =>
      checkSylvPoly4 (subFromRhs rhs P00) (subFromRhs rhs P11) P01

private theorem assembleEntry_mem {F0_0 F0_1 F0_2 F1_0 F1_1 F1_2 m0 m1 : IAff}
    {t f00 f01 f02 f10 f11 f12 v0 v1 : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hf00 : F0_0.Mem t f00) (hf01 : F0_1.Mem t f01) (hf02 : F0_2.Mem t f02)
    (hf10 : F1_0.Mem t f10) (hf11 : F1_1.Mem t f11) (hf12 : F1_2.Mem t f12)
    (hm0 : m0.Mem t v0) (hm1 : m1.Mem t v1) :
    (assembleEntry F0_0 F0_1 F0_2 F1_0 F1_1 F1_2 m0 m1).Mem t
      (f00 * v0 + f10 * v1)
      (f01 * v0 + f11 * v1)
      ((f02 * v0 + f12 * v1) - (f00 * v0 + f10 * v1))
      (-(f01 * v0 + f11 * v1))
      (-(f02 * v0 + f12 * v1)) := by
  have hq0 := mem_addA (mem_mulA ht0 ht1 hf00 hm0) (mem_mulA ht0 ht1 hf10 hm1)
  have hq1 := mem_addA (mem_mulA ht0 ht1 hf01 hm0) (mem_mulA ht0 ht1 hf11 hm1)
  have hq2 := mem_addA (mem_mulA ht0 ht1 hf02 hm0) (mem_mulA ht0 ht1 hf12 hm1)
  exact ⟨hq0, hq1, mem_subA hq2 hq0, mem_negA hq1, mem_negA hq2⟩

set_option maxHeartbeats 800000 in
theorem checkCompactLeaf_sound {ctx : CompactCtx} {cL cR : ℤ} {v : Param}
    (hb : v.b ≤ 11 / 50) (hctx : ctx.Valid v)
    (hcL0 : 0 ≤ cL) (hcLR : cL ≤ cR)
    (hok : checkCompactLeaf ctx cL cR = true)
    {w : Fin 4 → ℝ} (hw : ∑ r : Fin 4, w r ^ 2 = 1)
    {c : ℝ} (hc_lo : (cL : ℝ) / S ≤ c) (hc_hi : c ≤ (cR : ℝ) / S) :
    W1SecondDerivLHS v w c ≤ (1 + c ^ 2) / (1 + v.b * c ^ 2) := by
  have hS := S_real_pos
  have hSi := S_int_pos
  have hc0 : 0 ≤ c := (div_nonneg (by exact_mod_cast hcL0) hS.le).trans hc_lo
  obtain ⟨hbL0, hb_mem, hb_iv_mem, h1b_mem, hg0_hi, hg1_hi, hg2_hi,
    hXR0_pos, hXR1_pos, hXR2_pos, hXR1_le, hXR2_le, hX0, hX1, hX2,
    h_wt2_0, h_wme0, h_wsme3_0, h_wme2_0, h_wmo0, h_wsme0, h_w12me0,
    h_wt2_1, h_wme1, h_wsme3_1, h_wme2_1, h_wmo1, h_wsme1, h_w12me1,
    h_wme2, h_wsme3_2, h_wme2_2,
    hm0_00, hm0_01, hm0_11, hm1_00, hm1_01, hm1_11⟩ := hctx
  -- Normalized slice coordinate t ∈ [0, 1]:
  let t : ℝ := if cL = cR then 0 else (c * S - cL) / ((cR : ℝ) - cL)
  have ht0 : 0 ≤ t := by
    dsimp only [t]; split_ifs with heq
    · exact le_rfl
    · have hlt : (cL : ℝ) < cR := Int.cast_lt.mpr (lt_of_le_of_ne hcLR heq)
      have hcS : (cL : ℝ) ≤ c * S := (div_le_iff₀ hS).mp hc_lo
      exact div_nonneg (sub_nonneg.mpr hcS) (sub_pos.mpr hlt).le
  have ht1 : t ≤ 1 := by
    dsimp only [t]; split_ifs with heq
    · exact zero_le_one
    · have hlt : (cL : ℝ) < cR := Int.cast_lt.mpr (lt_of_le_of_ne hcLR heq)
      have hcS : c * S ≤ (cR : ℝ) := (le_div_iff₀ hS).mp hc_hi
      exact (div_le_one (sub_pos.mpr hlt)).mpr (by linarith only [hcS])
  have hcA_mem : (⟨cL, cR - cL, 0⟩ : IAff).Mem t c := by
    unfold IAff.Mem
    dsimp only [t]
    split_ifs with heq
    · have hc_eq : c = (cL : ℝ) / S := by
        subst heq; linarith only [hc_lo, hc_hi]
      rw [hc_eq]; simp [S]
    · have hne : (cR : ℝ) - cL ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm heq)
      have hid : ((cL : ℝ) + ((cR - cL : ℤ) : ℝ) * ((c * S - cL) / ((cR : ℝ) - cL))) / (iaffScale : ℝ) = c := by
        simp only [S] at hne ⊢; push_cast; field_simp [hS.ne', hne]; ring
      rw [hid, sub_self, abs_zero]; simp
  unfold checkCompactLeaf at hok
  rcases ite_false_true hok with ⟨hdom_guard, hok⟩
  have hdom_pos : 0 < S - cdiv (ctx.bR * cdiv (cR * ctx.XR0) S) S := not_le.mp hdom_guard
  have h1bcx_pos : ∀ {XRk : ℤ} {x : ℝ}, XRk ≤ ctx.XR0 → |x| ≤ (XRk : ℝ) / S → 0 < 1 + v.b * c * x := by
    intro XRk x hXle hx
    have hx0 : |x| ≤ (ctx.XR0 : ℝ) / S := hx.trans (div_le_div_of_nonneg_right (by exact_mod_cast hXle) hS.le)
    have hcx : c * |x| ≤ ((cdiv (cR * ctx.XR0) S : ℤ) : ℝ) / S :=
      cdiv_mul_hi hc0 (abs_nonneg x) hc_hi hx0
    have hbcx : v.b * (c * |x|) ≤ ((cdiv (ctx.bR * cdiv (cR * ctx.XR0) S) S : ℤ) : ℝ) / S :=
      cdiv_mul_hi v.hb0.le (mul_nonneg hc0 (abs_nonneg x)) hb_mem.2 hcx
    have hlt1 : ((cdiv (ctx.bR * cdiv (cR * ctx.XR0) S) S : ℤ) : ℝ) / S < 1 :=
      (div_lt_one hS).mpr (by exact_mod_cast (by omega : cdiv (ctx.bR * cdiv (cR * ctx.XR0) S) S < S))
    have habs : |v.b * c * x| < 1 := by
      rw [abs_mul, abs_mul, abs_of_pos v.hb0, abs_of_nonneg hc0, mul_assoc]
      exact lt_of_le_of_lt hbcx hlt1
    linarith only [(abs_lt.mp habs).1]
  rcases peelBindA hok with ⟨cA, hcA_eq, hok⟩
  rw [hcA_eq] at hcA_mem; clear hcA_eq
  rcases peelBindA hok with ⟨c2A, hc2A_eq, hok⟩
  have hc2A_mem : c2A.Mem t (c ^ 2) := by rw [← hc2A_eq]; exact mem_sqA ht0 ht1 hcA_mem
  clear hc2A_eq
  rcases peelBindA hok with ⟨denA, hdenA_eq, hok⟩
  rcases ite_false_true hok with ⟨hdenA_le, hok⟩
  have hdenA_pos : 0 < denA.lo := not_le.mp hdenA_le
  have hdenA_mem : denA.Mem t (1 + v.b * c ^ 2) := by
    rw [← hdenA_eq]; simpa using mem_addA (IAff.mem_const 1 t) (mem_mulA ht0 ht1 (hb_iv_mem t) hc2A_mem)
  clear hdenA_eq
  rcases peelBindOptBool hok with ⟨ld, hld_eq, hok⟩
  obtain ⟨_, hld_mem⟩ := mem_log1pDivBWide ht0 ht1 v.hb0 hb_mem.2 hc2A_mem (hb_iv_mem t) hld_eq
  clear hld_eq
  rcases peelBindA hok with ⟨hld, hhld_eq, hok⟩
  have hhld_mem : hld.Mem t ((Real.log (1 + v.b * c ^ 2) / v.b) * ((1 : ℝ) / 2)) := by
    rw [← hhld_eq]; simpa using mem_scaleA (num := 1) (den := 2) ht0 ht1 (by norm_num) hld_mem
  clear hhld_eq hld_mem
  rcases peelBindOptBool hok with ⟨⟨Ah0, Bh0, Ch0⟩, hs0_eq, hok⟩
  rcases peelBindOptBool hok with ⟨⟨Ah1, Bh1, Ch1⟩, hs1_eq, hok⟩
  rcases peelBindOptBool hok with ⟨⟨Ah2, Bh2, Ch2⟩, hs2_eq, hok⟩
  obtain ⟨ak0, bk0, C2_0, A0, B0, C0, hak0, hbk0, hC2_0_0, hC2_0, hA0_0, hB0_0, hC0_0,
    hA0_mem, hB0_mem, hC0_mem, hsec0⟩ :=
    secantCoeffs_sound ht0 ht1 v.hb0 hb hb_mem.2 hc0 hcA_mem (hb_iv_mem t) (h1b_mem t) hhld_mem hs0_eq
  obtain ⟨ak1, bk1, C2_1, A1, B1, C1, hak1, hbk1, hC2_1_0, hC2_1, hA1_0, hB1_0, hC1_0,
    hA1_mem, hB1_mem, hC1_mem, hsec1⟩ :=
    secantCoeffs_sound ht0 ht1 v.hb0 hb hb_mem.2 hc0 hcA_mem (hb_iv_mem t) (h1b_mem t) hhld_mem hs1_eq
  obtain ⟨ak2, bk2, C2_2, A2, B2, C2, hak2, hbk2, hC2_2_0, hC2_2, hA2_0, hB2_0, hC2_0',
    hA2_mem, hB2_mem, hC2_mem, hsec2⟩ :=
    secantCoeffs_sound ht0 ht1 v.hb0 hb hb_mem.2 hc0 hcA_mem (hb_iv_mem t) (h1b_mem t) hhld_mem hs2_eq
  clear hs0_eq hs1_eq hs2_eq hhld_mem
  dsimp only at hok
  rcases peelBindA hok with ⟨Bg0, hBg0_eq, hok⟩
  rcases peelBindA hok with ⟨Cg20, hCg20_eq, hok⟩
  rcases peelBindA hok with ⟨Bg1, hBg1_eq, hok⟩
  rcases peelBindA hok with ⟨Cg21, hCg21_eq, hok⟩
  rcases peelBindA hok with ⟨Bg2, hBg2_eq, hok⟩
  rcases peelBindA hok with ⟨Cg22, hCg22_eq, hok⟩
  rcases peelBindA hok with ⟨E2, hE2_eq, hok⟩
  rcases peelBindA hok with ⟨E3, hE3_eq, hok⟩
  rcases peelBindA hok with ⟨E4, hE4_eq, hok⟩
  rcases peelBindA hok with ⟨t2A0, ht2A0_eq, hok⟩
  rcases peelBindA hok with ⟨tCmo0, htCmo0_eq, hok⟩
  rcases peelBindA hok with ⟨F0_0, hF0_0_eq, hok⟩
  rcases peelBindA hok with ⟨F0_1, hF0_1_eq, hok⟩
  rcases peelBindA hok with ⟨F0_2, hF0_2_eq, hok⟩
  rcases peelBindA hok with ⟨t2A1, ht2A1_eq, hok⟩
  rcases peelBindA hok with ⟨tCmo1, htCmo1_eq, hok⟩
  rcases peelBindA hok with ⟨F1_0, hF1_0_eq, hok⟩
  rcases peelBindA hok with ⟨F1_1, hF1_1_eq, hok⟩
  rcases peelBindA hok with ⟨F1_2, hF1_2_eq, hok⟩
  rcases peelBindA hok with ⟨rhs, hrhs_eq, hok⟩
  -- `IAff.Mem` for scaled coefficients:
  have hBg0_m : Bg0.Mem t (B0 * ((ctx.invGR0 : ℝ) / S)) := by rw [← hBg0_eq]; exact mem_scaleA ht0 ht1 hSi hB0_mem
  have hCg20_m : Cg20.Mem t (C0 * ((ctx.invGR0 : ℝ) / S) * ((ctx.invGR0 : ℝ) / S)) := by
    rw [← hCg20_eq]; exact mem_scaleA ht0 ht1 hSi (mem_scaleA ht0 ht1 hSi hC0_mem)
  have hBg1_m : Bg1.Mem t (B1 * ((ctx.invGR1 : ℝ) / S)) := by rw [← hBg1_eq]; exact mem_scaleA ht0 ht1 hSi hB1_mem
  have hCg21_m : Cg21.Mem t (C1 * ((ctx.invGR1 : ℝ) / S) * ((ctx.invGR1 : ℝ) / S)) := by
    rw [← hCg21_eq]; exact mem_scaleA ht0 ht1 hSi (mem_scaleA ht0 ht1 hSi hC1_mem)
  have hBg2_m : Bg2.Mem t (B2 * ((ctx.invGR2 : ℝ) / S)) := by rw [← hBg2_eq]; exact mem_scaleA ht0 ht1 hSi hB2_mem
  have hCg22_m : Cg22.Mem t (C2 * ((ctx.invGR2 : ℝ) / S) * ((ctx.invGR2 : ℝ) / S)) := by
    rw [← hCg22_eq]; exact mem_scaleA ht0 ht1 hSi (mem_scaleA ht0 ht1 hSi hC2_mem)
  clear hBg0_eq hCg20_eq hBg1_eq hCg21_eq hBg2_eq hCg22_eq
  set e2_v := A0 * ((ctx.wme0 : ℝ) / S) + A1 * ((ctx.wme1 : ℝ) / S) + A2 * ((ctx.wme2 : ℝ) / S)
  set e3_v := (B0 * ((ctx.invGR0 : ℝ) / S)) * ((ctx.wsme3_0 : ℝ) / S) +
              (B1 * ((ctx.invGR1 : ℝ) / S)) * ((ctx.wsme3_1 : ℝ) / S) +
              (B2 * ((ctx.invGR2 : ℝ) / S)) * ((ctx.wsme3_2 : ℝ) / S)
  set e4_v := (C0 * ((ctx.invGR0 : ℝ) / S) * ((ctx.invGR0 : ℝ) / S)) * ((ctx.wme2_0 : ℝ) / S) +
              (C1 * ((ctx.invGR1 : ℝ) / S) * ((ctx.invGR1 : ℝ) / S)) * ((ctx.wme2_1 : ℝ) / S) +
              (C2 * ((ctx.invGR2 : ℝ) / S) * ((ctx.invGR2 : ℝ) / S)) * ((ctx.wme2_2 : ℝ) / S)
  have hE2_m : E2.Mem t e2_v := by
    rw [← hE2_eq]; exact mem_addA (mem_addA (mem_scaleA ht0 ht1 hSi hA0_mem) (mem_scaleA ht0 ht1 hSi hA1_mem)) (mem_scaleA ht0 ht1 hSi hA2_mem)
  have hE3_m : E3.Mem t e3_v := by
    rw [← hE3_eq]; exact mem_addA (mem_addA (mem_scaleA ht0 ht1 hSi hBg0_m) (mem_scaleA ht0 ht1 hSi hBg1_m)) (mem_scaleA ht0 ht1 hSi hBg2_m)
  have hE4_m : E4.Mem t e4_v := by
    rw [← hE4_eq]; exact mem_addA (mem_addA (mem_scaleA ht0 ht1 hSi hCg20_m) (mem_scaleA ht0 ht1 hSi hCg21_m)) (mem_scaleA ht0 ht1 hSi hCg22_m)
  clear hE2_eq hE3_eq hE4_eq
  set f00_v := A0 * ((ctx.wt2_0 : ℝ) / S) + (C0 * ((ctx.invGR0 : ℝ) / S) * ((ctx.invGR0 : ℝ) / S)) * ((ctx.wmo0 : ℝ) / S)
  set f01_v := (B0 * ((ctx.invGR0 : ℝ) / S)) * ((ctx.wsme0 : ℝ) / S)
  set f02_v := (C0 * ((ctx.invGR0 : ℝ) / S) * ((ctx.invGR0 : ℝ) / S)) * ((ctx.w12me0 : ℝ) / S) -
               (C0 * ((ctx.invGR0 : ℝ) / S) * ((ctx.invGR0 : ℝ) / S)) * ((ctx.wmo0 : ℝ) / S)
  have ht2A0_m : t2A0.Mem t (A0 * ((ctx.wt2_0 : ℝ) / S)) := by rw [← ht2A0_eq]; exact mem_scaleA ht0 ht1 hSi hA0_mem
  have htCmo0_m : tCmo0.Mem t ((C0 * ((ctx.invGR0 : ℝ) / S) * ((ctx.invGR0 : ℝ) / S)) * ((ctx.wmo0 : ℝ) / S)) := by
    rw [← htCmo0_eq]; exact mem_scaleA ht0 ht1 hSi hCg20_m
  have hF0_0_m : F0_0.Mem t f00_v := by rw [← hF0_0_eq]; exact mem_addA ht2A0_m htCmo0_m
  have hF0_1_m : F0_1.Mem t f01_v := by rw [← hF0_1_eq]; exact mem_scaleA ht0 ht1 hSi hBg0_m
  have hF0_2_m : F0_2.Mem t f02_v := by rw [← hF0_2_eq]; exact mem_subA (mem_scaleA ht0 ht1 hSi hCg20_m) htCmo0_m
  clear ht2A0_eq htCmo0_eq hF0_0_eq hF0_1_eq hF0_2_eq
  set f10_v := A1 * ((ctx.wt2_1 : ℝ) / S) + (C1 * ((ctx.invGR1 : ℝ) / S) * ((ctx.invGR1 : ℝ) / S)) * ((ctx.wmo1 : ℝ) / S)
  set f11_v := (B1 * ((ctx.invGR1 : ℝ) / S)) * ((ctx.wsme1 : ℝ) / S)
  set f12_v := (C1 * ((ctx.invGR1 : ℝ) / S) * ((ctx.invGR1 : ℝ) / S)) * ((ctx.w12me1 : ℝ) / S) -
               (C1 * ((ctx.invGR1 : ℝ) / S) * ((ctx.invGR1 : ℝ) / S)) * ((ctx.wmo1 : ℝ) / S)
  have ht2A1_m : t2A1.Mem t (A1 * ((ctx.wt2_1 : ℝ) / S)) := by rw [← ht2A1_eq]; exact mem_scaleA ht0 ht1 hSi hA1_mem
  have htCmo1_m : tCmo1.Mem t ((C1 * ((ctx.invGR1 : ℝ) / S) * ((ctx.invGR1 : ℝ) / S)) * ((ctx.wmo1 : ℝ) / S)) := by
    rw [← htCmo1_eq]; exact mem_scaleA ht0 ht1 hSi hCg21_m
  have hF1_0_m : F1_0.Mem t f10_v := by rw [← hF1_0_eq]; exact mem_addA ht2A1_m htCmo1_m
  have hF1_1_m : F1_1.Mem t f11_v := by rw [← hF1_1_eq]; exact mem_scaleA ht0 ht1 hSi hBg1_m
  have hF1_2_m : F1_2.Mem t f12_v := by rw [← hF1_2_eq]; exact mem_subA (mem_scaleA ht0 ht1 hSi hCg21_m) htCmo1_m
  clear ht2A1_eq htCmo1_eq hF1_0_eq hF1_1_eq hF1_2_eq
  set rhs_v := (1 + c ^ 2) / (1 + v.b * c ^ 2)
  have hrhs_m : rhs.Mem t rhs_v := by
    rw [← hrhs_eq]
    exact mem_divA ht0 ht1 (by simpa using mem_addA (IAff.mem_const 1 t) hc2A_mem) hdenA_mem hdenA_pos
  clear hrhs_eq
  -- Polynomial enclosures for P00, P01, P11 and Sylvester polynomials:
  set v0_00 := (-4 * Lo00 v.b - 4 * Lo10 v.b) ^ 2
  set v0_01 := (-4 * Lo00 v.b - 4 * Lo10 v.b) * (-4 * Lo11 v.b)
  set v0_11 := (-4 * Lo11 v.b) ^ 2
  set v1_00 := (-2 * Lo00 v.b + 2 * Lo10 v.b) ^ 2
  set v1_01 := (-2 * Lo00 v.b + 2 * Lo10 v.b) * (2 * Lo11 v.b)
  set v1_11 := (2 * Lo11 v.b) ^ 2
  have hQ00 := assembleEntry_mem ht0 ht1 hF0_0_m hF0_1_m hF0_2_m hF1_0_m hF1_1_m hF1_2_m (hm0_00 t) (hm1_00 t)
  have hP01 := assembleEntry_mem ht0 ht1 hF0_0_m hF0_1_m hF0_2_m hF1_0_m hF1_1_m hF1_2_m (hm0_01 t) (hm1_01 t)
  have hQ11 := assembleEntry_mem ht0 ht1 hF0_0_m hF0_1_m hF0_2_m hF1_0_m hF1_1_m hF1_2_m (hm0_11 t) (hm1_11 t)
  have haddEv : ∀ {P : Poly4} {a0 a1 a2 a3 a4 : ℝ}, P.Mem t a0 a1 a2 a3 a4 →
      (subFromRhs rhs (addEven P E2 E3 E4)).Mem t
        (rhs_v - a0) (-a1) (-(a2 + e2_v)) (-(a3 + e3_v)) (-(a4 + e4_v)) := by
    intro P a0 a1 a2 a3 a4 ⟨m0, m1, m2, m3, m4⟩
    exact ⟨mem_subA hrhs_m m0, mem_negA m1, mem_negA (mem_addA m2 hE2_m),
      mem_negA (mem_addA m3 hE3_m), mem_negA (mem_addA m4 hE4_m)⟩
  set r := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2_eq : r ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hr2_le1 : w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by
    have := hw; rw [Fin.sum_univ_four] at this
    nlinarith only [this, sq_nonneg (w 2), sq_nonneg (w 3)]
  have hr1 : r ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr2_le1
  obtain ⟨hsylv1, hsylv2⟩ := checkSylvPoly4_sound ht0 ht1 hr0 hr1 (haddEv hQ00) (haddEv hQ11) hP01 hok
  -- Connect W1SecondDerivLHS to the `S¹` quadratic form at `(u0, u1)` and `r`:
  obtain ⟨u0, u1, hu01, ho0_eq, ho1_eq⟩ := exists_odd_unit v.b hw
  rw [← hr2_eq] at ho0_eq ho1_eq
  set Q0_u := (u0 * (-4 * Lo00 v.b - 4 * Lo10 v.b) + u1 * (-4 * Lo11 v.b)) ^ 2
  set Q1_u := (u0 * (-2 * Lo00 v.b + 2 * Lo10 v.b) + u1 * (2 * Lo11 v.b)) ^ 2
  set p00_r := poly4Eval (f00_v * v0_00 + f10_v * v1_00) (f01_v * v0_00 + f11_v * v1_00)
    ((f02_v * v0_00 + f12_v * v1_00) - (f00_v * v0_00 + f10_v * v1_00) + e2_v)
    (-(f01_v * v0_00 + f11_v * v1_00) + e3_v) (-(f02_v * v0_00 + f12_v * v1_00) + e4_v) r
  set p01_r := poly4Eval (f00_v * v0_01 + f10_v * v1_01) (f01_v * v0_01 + f11_v * v1_01)
    ((f02_v * v0_01 + f12_v * v1_01) - (f00_v * v0_01 + f10_v * v1_01))
    (-(f01_v * v0_01 + f11_v * v1_01)) (-(f02_v * v0_01 + f12_v * v1_01)) r
  set p11_r := poly4Eval (f00_v * v0_11 + f10_v * v1_11) (f01_v * v0_11 + f11_v * v1_11)
    ((f02_v * v0_11 + f12_v * v1_11) - (f00_v * v0_11 + f10_v * v1_11) + e2_v)
    (-(f01_v * v0_11 + f11_v * v1_11) + e3_v) (-(f02_v * v0_11 + f12_v * v1_11) + e4_v) r
  have hsylv_A : 0 < rhs_v - p00_r := by
    refine lt_of_lt_of_eq hsylv1 ?_; simp only [p00_r, poly4Eval]; ring
  have hsylv_D : 0 < (rhs_v - p00_r) * (rhs_v - p11_r) - p01_r ^ 2 := by
    refine lt_of_lt_of_eq hsylv2 ?_; simp only [p00_r, p11_r, p01_r, poly4Eval]; ring
  have hs1_bound : u0 ^ 2 * p00_r + 2 * u0 * u1 * p01_r + u1 ^ 2 * p11_r ≤ rhs_v :=
    sylv_s1_le hu01 hsylv_A hsylv_D
  -- Show W1SecondDerivLHS ≤ u0^2 * p00_r + 2 * u0 * u1 * p01_r + u1^2 * p11_r:
  set R := Real.sqrt (1 + v.b * c ^ 2)
  let phi (x : ℝ) : ℝ := (|1 + v.b * c * x| / R) ^ ((1 - v.b) / v.b)
  have hlhs_expand : W1SecondDerivLHS v w c =
      (1 / (16 * v.g 0)) * ((eVec v.b w 0 + oVec v.b w 0) ^ 2 * phi ((eVec v.b w 0 + oVec v.b w 0) / v.g 0) +
        (eVec v.b w 0 - oVec v.b w 0) ^ 2 * phi ((eVec v.b w 0 - oVec v.b w 0) / v.g 0)) +
      (4 / (16 * v.g 1)) * ((eVec v.b w 1 + oVec v.b w 1) ^ 2 * phi ((eVec v.b w 1 + oVec v.b w 1) / v.g 1) +
        (eVec v.b w 1 - oVec v.b w 1) ^ 2 * phi ((eVec v.b w 1 - oVec v.b w 1) / v.g 1)) +
      (6 / (16 * v.g 2)) * (eVec v.b w 2 ^ 2 * phi (eVec v.b w 2 / v.g 2)) := by
    unfold W1SecondDerivLHS
    simp_rw [d_eq_eVec_add_oVec]
    rw [Fin.sum_univ_five]
    have hg4 : v.g 4 = v.g 0 := rfl
    have hg3 : v.g 3 = v.g 1 := rfl
    have he4 : eVec v.b w 4 = eVec v.b w 0 := eVec_rev v.b w 0
    have he3 : eVec v.b w 3 = eVec v.b w 1 := eVec_rev v.b w 1
    have ho4 : oVec v.b w 4 = -oVec v.b w 0 := oVec_rev v.b w 0
    have ho3 : oVec v.b w 3 = -oVec v.b w 1 := oVec_rev v.b w 1
    have ho2 : oVec v.b w 2 = 0 := oVec_two v.b w
    have hw0 : (ways (0 : Count 4) : ℝ) = 1 := by simp [ways, Nat.choose]
    have hw1 : (ways (1 : Count 4) : ℝ) = 4 := by simp [ways, Nat.choose]
    have hw2 : (ways (2 : Count 4) : ℝ) = 6 := by simp [ways, Nat.choose]
    have hw3 : (ways (3 : Count 4) : ℝ) = 4 := by simp [ways, Nat.choose]
    have hw4 : (ways (4 : Count 4) : ℝ) = 1 := by simp [ways, Nat.choose]
    rw [hw0, hw1, hw2, hw3, hw4, hg4, hg3, he4, he3, ho4, ho3, ho2]
    simp only [phi, R, add_zero, sub_eq_add_neg]; ring
  have he_abs : ∀ k : Count 4, |eVec v.b w k| ≤ Real.sqrt (meVal v.b k) * r := by
    intro k
    have h1 := eVec_sq_le v.hb0.le w k
    have hme_nn : 0 ≤ meVal v.b k := by fin_cases k <;> simp [meVal] <;> linarith [v.hb0]
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (eVec v.b w k ^ 2) ≤ Real.sqrt (meVal v.b k * (w 0 ^ 2 + w 1 ^ 2)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (meVal v.b k) * r := Real.sqrt_mul hme_nn _
  have hro2_sub : w 2 ^ 2 + w 3 ^ 2 = 1 - r ^ 2 := by
    rw [hr2_eq]; have := hw; rw [Fin.sum_univ_four] at this; linarith only [this]
  have hphi_sec : ∀ {k : Count 4} {XRk : ℤ} {ak bk C2k x : ℝ},
      XRk ≤ ctx.XR0 → |x| ≤ (XRk : ℝ) / S →
      (∀ z : ℝ, z ≤ (XRk : ℝ) / S → 0 < 1 + v.b * c * z → ((1 + v.b * c * z) / R) ^ ((1 - v.b) / v.b) ≤ ak + bk * z + C2k * z ^ 2) →
      phi x ≤ ak + bk * x + C2k * x ^ 2 := by
    intro k XRk ak bk C2k x hXle hx hsec
    have hpos := h1bcx_pos hXle hx
    dsimp only [phi]
    rw [abs_of_pos hpos]
    exact hsec x ((le_abs_self x).trans hx) hpos
  have hd0 := d_sq_le_sum v.hb0.le hb hw 0
  have hd1 := d_sq_le_sum v.hb0.le hb hw 1
  have hx0_p : |(eVec v.b w 0 + oVec v.b w 0) / v.g 0| ≤ (ctx.XR0 : ℝ) / S := by
    rw [abs_div, abs_of_pos (v.g_pos 0), ← Real.sqrt_sq_eq_abs]
    exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hd0.1) (v.g_pos 0).le).trans hX0
  have hx0_m : |(eVec v.b w 0 - oVec v.b w 0) / v.g 0| ≤ (ctx.XR0 : ℝ) / S := by
    rw [abs_div, abs_of_pos (v.g_pos 0), ← Real.sqrt_sq_eq_abs]
    exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hd0.2) (v.g_pos 0).le).trans hX0
  have hx1_p : |(eVec v.b w 1 + oVec v.b w 1) / v.g 1| ≤ (ctx.XR1 : ℝ) / S := by
    rw [abs_div, abs_of_pos (v.g_pos 1), ← Real.sqrt_sq_eq_abs]
    exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hd1.1) (v.g_pos 1).le).trans hX1
  have hx1_m : |(eVec v.b w 1 - oVec v.b w 1) / v.g 1| ≤ (ctx.XR1 : ℝ) / S := by
    rw [abs_div, abs_of_pos (v.g_pos 1), ← Real.sqrt_sq_eq_abs]
    exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hd1.2) (v.g_pos 1).le).trans hX1
  have hx2_e : |eVec v.b w 2 / v.g 2| ≤ (ctx.XR2 : ℝ) / S := by
    rw [abs_div, abs_of_pos (v.g_pos 2)]
    have he2_le : |eVec v.b w 2| ≤ Real.sqrt (meVal v.b 2) :=
      (he_abs 2).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hr1)
    exact (div_le_div_of_nonneg_right he2_le (v.g_pos 2).le).trans hX2
  have hmaj0 := pair_quartic_majorant
    (div_nonneg zero_le_one (mul_nonneg (by norm_num) (v.g_pos 0).le)) (v.g_pos 0) hg0_hi
    hr0 hr1 (sq_nonneg _) hak0 hbk0 hC2_0_0 hC2_0 hA0_0 hB0_0 hC0_0
    (hphi_sec (k := 0) le_rfl hx0_p hsec0) (hphi_sec (k := 0) le_rfl hx0_m hsec0)
    (by rw [hr2_eq]; exact eVec_sq_le v.hb0.le w 0) (by simp [meVal]; linarith only [v.hb0])
    (he_abs 0) (Real.sqrt_nonneg _)
    (by rw [← hro2_sub]; exact oVec_sq_le v.hb0.le hb w 0) (by simp [moVal]; linarith only [hb])
    ho0_eq h_wt2_0 h_wme0 h_wsme3_0 h_wme2_0 h_wmo0 h_wsme0 h_w12me0
  have hmaj1 := pair_quartic_majorant
    (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (v.g_pos 1).le)) (v.g_pos 1) hg1_hi
    hr0 hr1 (sq_nonneg _) hak1 hbk1 hC2_1_0 hC2_1 hA1_0 hB1_0 hC1_0
    (hphi_sec (k := 1) hXR1_le hx1_p hsec1) (hphi_sec (k := 1) hXR1_le hx1_m hsec1)
    (by rw [hr2_eq]; exact eVec_sq_le v.hb0.le w 1) (by simp [meVal]; linarith only [v.hb0])
    (he_abs 1) (Real.sqrt_nonneg _)
    (by rw [← hro2_sub]; exact oVec_sq_le v.hb0.le hb w 1) (by simp [moVal]; linarith only [hb])
    ho1_eq h_wt2_1 h_wme1 h_wsme3_1 h_wme2_1 h_wmo1 h_wsme1 h_w12me1
  have hmaj2 := mid_quartic_majorant
    (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (v.g_pos 2).le)) (v.g_pos 2) hg2_hi hr0
    hak2 hbk2 hC2_2_0 hC2_2 hA2_0 hB2_0 hC2_0'
    (hphi_sec (k := 2) hXR2_le hx2_e hsec2)
    (by rw [hr2_eq]; exact eVec_sq_le v.hb0.le w 2) (he_abs 2)
    h_wme2 h_wsme3_2 h_wme2_2
  -- Exact polynomial identity connecting the majorant sum to `u0^2 * p00_r + 2 * u0 * u1 * p01_r + u1^2 * p11_r`:
  have hpoly_id :
      ((A0 * ((ctx.wme0 : ℝ) / S)) * r ^ 2 + ((B0 * ((ctx.invGR0 : ℝ) / S)) * ((ctx.wsme3_0 : ℝ) / S)) * r ^ 3 +
        ((C0 * ((ctx.invGR0 : ℝ) / S) * ((ctx.invGR0 : ℝ) / S)) * ((ctx.wme2_0 : ℝ) / S)) * r ^ 4 +
        (1 - r ^ 2) * Q0_u * (f00_v + f01_v * r + f02_v * r ^ 2)) +
      ((A1 * ((ctx.wme1 : ℝ) / S)) * r ^ 2 + ((B1 * ((ctx.invGR1 : ℝ) / S)) * ((ctx.wsme3_1 : ℝ) / S)) * r ^ 3 +
        ((C1 * ((ctx.invGR1 : ℝ) / S) * ((ctx.invGR1 : ℝ) / S)) * ((ctx.wme2_1 : ℝ) / S)) * r ^ 4 +
        (1 - r ^ 2) * Q1_u * (f10_v + f11_v * r + f12_v * r ^ 2)) +
      ((A2 * ((ctx.wme2 : ℝ) / S)) * r ^ 2 + ((B2 * ((ctx.invGR2 : ℝ) / S)) * ((ctx.wsme3_2 : ℝ) / S)) * r ^ 3 +
        ((C2 * ((ctx.invGR2 : ℝ) / S) * ((ctx.invGR2 : ℝ) / S)) * ((ctx.wme2_2 : ℝ) / S)) * r ^ 4) =
      u0 ^ 2 * p00_r + 2 * u0 * u1 * p01_r + u1 ^ 2 * p11_r := by
    have hE_u : e2_v * r ^ 2 + e3_v * r ^ 3 + e4_v * r ^ 4 =
        (u0 ^ 2 + u1 ^ 2) * (e2_v * r ^ 2 + e3_v * r ^ 3 + e4_v * r ^ 4) := by
      rw [hu01, one_mul]
    have hQ0_exp : Q0_u = u0 ^ 2 * v0_00 + 2 * u0 * u1 * v0_01 + u1 ^ 2 * v0_11 := by
      simp only [Q0_u, v0_00, v0_01, v0_11]; ring
    have hQ1_exp : Q1_u = u0 ^ 2 * v1_00 + 2 * u0 * u1 * v1_01 + u1 ^ 2 * v1_11 := by
      simp only [Q1_u, v1_00, v1_01, v1_11]; ring
    simp only [p00_r, p01_r, p11_r, poly4Eval]
    rw [hQ0_exp, hQ1_exp]
    linear_combination hE_u
  rw [hlhs_expand]
  linarith only [hmaj0, hmaj1, hmaj2, hpoly_id, hs1_bound]

def checkCompactSlice (ctx : CompactCtx) : Nat → ℤ → ℤ → Bool
  | 0, cL, cR => checkCompactLeaf ctx cL cR
  | fuel + 1, cL, cR =>
    if checkCompactLeaf ctx cL cR then true
    else
      bindZ ((cL + cR) / 2) fun cM =>
      checkCompactSlice ctx fuel cL cM && checkCompactSlice ctx fuel cM cR

theorem checkCompactSlice_sound {ctx : CompactCtx} {fuel : Nat} {cL cR : ℤ} {v : Param}
    (hb : v.b ≤ 11 / 50) (hctx : ctx.Valid v)
    (hcL0 : 0 ≤ cL) (hcLR : cL ≤ cR)
    (hok : checkCompactSlice ctx fuel cL cR = true)
    {w : Fin 4 → ℝ} (hw : ∑ r : Fin 4, w r ^ 2 = 1)
    {c : ℝ} (hc_lo : (cL : ℝ) / S ≤ c) (hc_hi : c ≤ (cR : ℝ) / S) :
    W1SecondDerivLHS v w c ≤ (1 + c ^ 2) / (1 + v.b * c ^ 2) := by
  induction fuel generalizing cL cR with
  | zero =>
    exact checkCompactLeaf_sound hb hctx hcL0 hcLR hok hw hc_lo hc_hi
  | succ fuel ih =>
    unfold checkCompactSlice at hok
    by_cases hleaf : checkCompactLeaf ctx cL cR = true
    · exact checkCompactLeaf_sound hb hctx hcL0 hcLR hleaf hw hc_lo hc_hi
    · simp only [hleaf, Bool.false_eq_true, ↓reduceIte, bindZ_eq, Bool.and_eq_true] at hok
      set cM := (cL + cR) / 2
      have hcLM : cL ≤ cM := by dsimp only [cM]; omega
      have hcMR : cM ≤ cR := by dsimp only [cM]; omega
      rcases le_total c ((cM : ℝ) / S) with hleft | hright
      · exact ih hcL0 hcLM hok.1 hc_lo hleft
      · exact ih (hcL0.trans hcLM) hcMR hok.2 hright hc_hi

def checkCompactSlices14 (ctx : CompactCtx) : Nat → Bool
  | 0 => true
  | k + 1 =>
    checkCompactSlice ctx 2 (((k : ℤ) * S) / 8) ((((k : ℤ) + 1) * S) / 8) &&
    checkCompactSlices14 ctx k

private theorem checkCompactSlices14_get {ctx : CompactCtx} {n j : Nat}
    (h : checkCompactSlices14 ctx n = true) (hj : j < n) :
    checkCompactSlice ctx 2 (((j : ℤ) * S) / 8) ((((j : ℤ) + 1) * S) / 8) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkCompactSlices14, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

def checkCompactStep (kb : Nat) : Bool :=
  bindOptBool (mkCompactCtx kb) fun ctx =>
  checkCompactSlices14 ctx 14

def checkCompactRange (k0 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => checkCompactStep k0 && checkCompactRange (k0 + 1) k

private theorem checkCompactRange_get {k0 len k : Nat}
    (h : checkCompactRange k0 len = true) (hk : k0 ≤ k) (hlt : k < k0 + len) :
    checkCompactStep k = true := by
  induction len generalizing k0 with
  | zero => omega
  | succ len ih =>
    simp only [checkCompactRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exact h.1
    · exact ih h.2 hgt (by omega)

theorem checkCompactStep_sound {kb : Nat} {v : Param}
    (hb : v.b ≤ 11 / 50)
    (hb_step : (kb : ℝ) / 400 ≤ v.b ∧ v.b ≤ ((kb : ℝ) + 1) / 400)
    (hok : checkCompactStep kb = true)
    {w : Fin 4 → ℝ} (hw : ∑ r : Fin 4, w r ^ 2 = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc_hi : c ≤ 7 / 4) :
    W1SecondDerivLHS v w c ≤ (1 + c ^ 2) / (1 + v.b * c ^ 2) := by
  unfold checkCompactStep at hok
  rcases peelBindOptBool hok with ⟨ctx, hctx_eq, hok⟩
  have hctx := mkCompactCtx_sound hb hb_step hctx_eq
  have hdiv8 : ∀ (n : ℤ), (n : ℝ) / 8 = (((n * S) / 8 : ℤ) : ℝ) / S := by
    intro n
    have hS8 : S = 8 * 125000000 := by unfold S iaffScale; norm_num
    rw [hS8]
    have hmul : (n * (8 * 125000000)) / 8 = n * 125000000 := by omega
    rw [hmul]; push_cast; ring
  by_cases htop : c = 7 / 4
  · have hj := checkCompactSlices14_get hok (j := 13) (by omega)
    refine checkCompactSlice_sound hb hctx ?_ ?_ hj hw ?_ ?_
    · exact Int.ediv_nonneg (mul_nonneg (by norm_num) S_int_pos.le) (by norm_num)
    · exact Int.ediv_le_ediv (by norm_num) (mul_le_mul_of_nonneg_right (by norm_num) S_int_pos.le)
    · rw [← hdiv8 ((13 : Nat) : ℤ), htop]; norm_num
    · rw [← hdiv8 (((13 : Nat) : ℤ) + 1), htop]; norm_num
  · have hclt : c < 7 / 4 := lt_of_le_of_ne hc_hi htop
    let j : Nat := ⌊c * 8⌋₊
    have hj_lt : j < 14 := (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith only [hclt])
    have hj_ok := checkCompactSlices14_get hok hj_lt
    refine checkCompactSlice_sound hb hctx ?_ ?_ hj_ok hw ?_ ?_
    · exact Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg j) S_int_pos.le) (by norm_num)
    · exact Int.ediv_le_ediv (by norm_num) (mul_le_mul_of_nonneg_right (by omega) S_int_pos.le)
    · rw [← hdiv8 (j : ℤ)]
      exact (div_le_iff₀ (by norm_num)).mpr (by simpa using Nat.floor_le (by positivity : 0 ≤ c * 8))
    · rw [← hdiv8 ((j : ℤ) + 1)]
      exact (le_div_iff₀ (by norm_num)).mpr (by simpa [Int.cast_add, Int.cast_natCast] using (Nat.lt_floor_add_one (c * 8)).le)

theorem checkCompactRange_sound
    (h0 : checkCompactRange 0 11 = true)
    (h1 : checkCompactRange 11 11 = true)
    (h2 : checkCompactRange 22 11 = true)
    (h3 : checkCompactRange 33 11 = true)
    (h4 : checkCompactRange 44 11 = true)
    (h5 : checkCompactRange 55 11 = true)
    (h6 : checkCompactRange 66 11 = true)
    (h7 : checkCompactRange 77 11 = true)
    (v : Param) (hb : v.b ≤ 11 / 50)
    {w : Fin 4 → ℝ} (hw : ∑ r : Fin 4, w r ^ 2 = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc_hi : c ≤ 7 / 4) :
    W1SecondDerivLHS v w c ≤ (1 + c ^ 2) / (1 + v.b * c ^ 2) := by
  have hget : ∀ kb < 88, checkCompactStep kb = true := by
    intro kb hkb
    rcases lt_or_ge kb 11 with h | h
    · exact checkCompactRange_get h0 (Nat.zero_le _) h
    rcases lt_or_ge kb 22 with h' | h'
    · exact checkCompactRange_get h1 h h'
    rcases lt_or_ge kb 33 with h'' | h''
    · exact checkCompactRange_get h2 h' h''
    rcases lt_or_ge kb 44 with h3' | h3'
    · exact checkCompactRange_get h3 h'' h3'
    rcases lt_or_ge kb 55 with h4' | h4'
    · exact checkCompactRange_get h4 h3' h4'
    rcases lt_or_ge kb 66 with h5' | h5'
    · exact checkCompactRange_get h5 h4' h5'
    rcases lt_or_ge kb 77 with h6' | h6'
    · exact checkCompactRange_get h6 h5' h6'
    · exact checkCompactRange_get h7 h6' hkb
  by_cases htop : v.b = 11 / 50
  · refine checkCompactStep_sound hb ?_ (hget 87 (by omega)) hw hc0 hc_hi
    rw [htop]; norm_num
  · have hblt : v.b < 11 / 50 := lt_of_le_of_ne hb htop
    let kb : Nat := ⌊v.b * 400⌋₊
    have hkb_lt : kb < 88 :=
      (Nat.floor_lt (mul_nonneg v.hb0.le (by norm_num))).mpr (by push_cast; linarith only [hblt])
    have hlo : (kb : ℝ) / 400 ≤ v.b :=
      (div_le_iff₀ (by norm_num)).mpr (Nat.floor_le (mul_nonneg v.hb0.le (by norm_num)))
    have hhi : v.b ≤ ((kb : ℝ) + 1) / 400 :=
      (le_div_iff₀ (by norm_num)).mpr (Nat.lt_floor_add_one (v.b * 400)).le
    exact checkCompactStep_sound hb ⟨hlo, hhi⟩ (hget kb hkb_lt) hw hc0 hc_hi

end TruthMines.Results.AdderFourth.Regime1
