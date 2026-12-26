module

public import TruthMines.Results.BinaryCubicCampana.QuarticChart

/-!
# Fixed-residual quartic stratum counting and exact `#μ₂(K_g)` fiber multiplicity

For a separable integer binary cubic form `F`, a fixed `SL₂(ℤ)` frame `A` with
`0 < (F.transform A).c3` (`F' = F.transform A`, `g = F'.cubicSpec`), and a residual index
`d ≥ 1`:
1. `chart_hits_stratum_iff` characterizes when a primitive lattice pair `(s, t) ∈ ℤ²` on a valid
   quartic chart `cd = ⟨F, A, α, p₀⟩` projects onto a point `(X₀ / g₀, Y₀ / g₀) ∈ stratum F B d`
   in terms of `Squarefree d`, the squarefree norm compatibility
   `natSqfree (g₀ * d) = natSqfree |N(α)|`, a periodic congruence condition modulo
   `M(cd, d, g₀) = cd.resTot * (g₀ * d)³`, and the `Cuts 28` archimedean condition `cd.testReal g₀`.
2. Deduplicating bounded descent multipliers modulo `g.ProjSqEquiv` produces a finite set of
   charts `reps` such that every `p ∈ stratum F B d` lifts to a unique chart `α ∈ reps` with
   exact fiber cardinality `#(g.mu2Finset) > 0`.
3. Summing `SphericalPoints.Region.primitive_error` at `X = B^(1/4)` across `reps`, valid divisors
   `g₀ ∣ cd.resTot`, and admissible residue classes yields the uniform fixed-`d` stratum asymptotic
   `|#(stratum F B d) - coeff d * √B| ≤ C_str * d^K_str * B^(3/8)` together with the exact
   positivity equivalence `0 < coeff d ↔ ∃ B₀ ≥ 1, (stratum F B₀ d).Nonempty`.
-/

@[expose] public section

open Finset TruthMines.Core.NumberTheory
open scoped Classical

noncomputable section

namespace BinaryCubicCampana

/-! ## Squarefree residual arithmetic and local congruence periodicity on a quartic chart -/

lemma pos_of_squarefree {d : ℕ} (hd : Squarefree d) : 0 < d :=
  Nat.pos_of_ne_zero fun h0 => by subst h0; exact not_squarefree_zero hd

lemma natSqfree_eq_imp_sq {A M : ℕ} (hA : 0 < A) (hM : 0 < M)
    (heq : natSqfree (A * M) = natSqfree A) : M = (natSqroot M) ^ 2 := by
  have hsq1 : natSqfree M = 1 := by
    apply Nat.eq_of_factorization_eq (natSqfree_pos M).ne' one_ne_zero
    intro p
    have h1 := congrArg (fun k => k.factorization p) heq
    rw [factorization_natSqfree (mul_ne_zero hA.ne' hM.ne'),
      factorization_natSqfree hA.ne', Nat.factorization_mul hA.ne' hM.ne',
      Finsupp.add_apply] at h1
    rw [factorization_natSqfree hM.ne', Nat.factorization_one, Finsupp.zero_apply]
    omega
  have hmul := natSqfree_mul_sq hM
  rw [hsq1, one_mul] at hmul
  exact hmul.symm

lemma residual_cube_of_squarefree {d : ℕ} (hd : Squarefree d) :
    Campana.Residual 2 (d ^ 3) := by
  have hd_pos : 0 < d := pos_of_squarefree hd
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hpr : p.Prime
  · have hle1 : d.factorization p ≤ 1 := hd.natFactorization_le_one p
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime d hpr, mul_zero]
    exact Or.inl rfl

lemma full_and_resRoot_of_cube_mul_sq {N d u : ℕ}
    (hd : Squarefree d) (hu : 0 < u) (hN : N = d ^ 3 * u ^ 2) :
    Campana.Full 2 N ∧ resRoot N = d := by
  have hd_pos : 0 < d := pos_of_squarefree hd
  have hr : Campana.Residual 2 (d ^ 3) := residual_cube_of_squarefree hd
  subst hN
  refine ⟨hr.full (pow_pos hd_pos 3) u, ?_⟩
  have hid := (Campana.identify (k := 2) (by decide) (pow_pos hd_pos 3) hu hr).1
  have hcube : resRoot (d ^ 3 * u ^ 2) ^ 3 = d ^ 3 := (resRoot_cube _).trans hid
  exact (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp hcube

lemma natSqfree_cube_mul_sq {a u : ℕ} (ha : 0 < a) (hu : 0 < u) :
    natSqfree (a ^ 3 * u ^ 2) = natSqfree a := by
  have hrew : a ^ 3 * u ^ 2 = a * (a * u) ^ 2 := by ring
  rw [hrew]
  exact natSqfree_mul_sq_right ha (mul_pos ha hu)

namespace ChartData

lemma exists_period_val (cd : ChartData) (d g0 : ℕ) :
    ∃ M : ℕ, M = cd.resTot * (g0 * d) ^ 3 :=
  ⟨cd.resTot * (g0 * d) ^ 3, rfl⟩

/-- Congruence period `M(cd, d, g₀) = cd.resTot * (g₀ * d)³` for divisor `g₀`, wrapped via
`Exists.choose` so `ZMod (cd.period d g₀)` never triggers symbolic `Nat.casesOn` unfolding of
`cd.resTot`. -/
def period (cd : ChartData) (d g0 : ℕ) : ℕ :=
  (exists_period_val cd d g0).choose

lemma period_eq (cd : ChartData) (d g0 : ℕ) :
    cd.period d g0 = cd.resTot * (g0 * d) ^ 3 :=
  (exists_period_val cd d g0).choose_spec

lemma origR_eq_act (cd : ChartData) (s t : ℤ) :
    (cd.xOrigR s t, cd.yOrigR s t) = cd.A.act (cd.xTildeR s t, cd.yTildeR s t) := rfl

attribute [local irreducible] ChartData.resTot ChartData.xOrigR ChartData.yOrigR

lemma period_pos {cd : ChartData} (h : cd.Valid) {d g0 : ℕ} (hd : 0 < d) (hg0 : 0 < g0) :
    0 < cd.period d g0 := by
  rw [cd.period_eq]
  exact mul_pos (cd.resTot_pos h) (pow_pos (mul_pos hg0 hd) 3)

/-- Admissible coprime residue classes modulo `M = cd.period d g₀`. -/
def admissibleClasses (cd : ChartData) (d g0 : ℕ) :
    Finset (ZMod (cd.period d g0) × ZMod (cd.period d g0)) :=
  let M := cd.period d g0
  if hM : 0 < M then
    letI : NeZero M := ⟨hM.ne'⟩
    Finset.univ.filter fun z : ZMod M × ZMod M =>
      IsCoprime z.1 z.2 ∧
      Nat.gcd cd.resTot (Int.gcd (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ))
        (cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ))) = g0 ∧
      (((g0 * d : ℕ) : ℤ) ^ 3) ∣
        cd.F.eval (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ),
          cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ))
  else ∅

lemma mem_admissibleClasses_iff {cd : ChartData} (h : cd.Valid) {d g0 : ℕ}
    (hd : 0 < d) (hg0 : 0 < g0)
    (z : ZMod (cd.period d g0) × ZMod (cd.period d g0)) :
    z ∈ cd.admissibleClasses d g0 ↔
      IsCoprime z.1 z.2 ∧
      Nat.gcd cd.resTot (Int.gcd (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ))
        (cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ))) = g0 ∧
      (((g0 * d : ℕ) : ℤ) ^ 3) ∣
        cd.F.eval (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ),
          cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ)) := by
  have hM : 0 < cd.period d g0 := cd.period_pos h hd hg0
  have : NeZero (cd.period d g0) := ⟨hM.ne'⟩
  unfold admissibleClasses
  simp only [hM, ↓reduceDIte, mem_filter, mem_univ, true_and]

attribute [irreducible] admissibleClasses

private lemma nat_gcd_mod_congr {R : ℕ} {a1 b1 a2 b2 : ℤ}
    (ha : (R : ℤ) ∣ (a1 - a2)) (hb : (R : ℤ) ∣ (b1 - b2)) :
    Nat.gcd R (Int.gcd a1 b1) = Nat.gcd R (Int.gcd a2 b2) := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    rw [← Int.natCast_dvd_natCast]
    have hdR : ((Nat.gcd R (Int.gcd a1 b1) : ℕ) : ℤ) ∣ (R : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hdG : ((Nat.gcd R (Int.gcd a1 b1) : ℕ) : ℤ) ∣ (Int.gcd a1 b1 : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hda1 : ((Nat.gcd R (Int.gcd a1 b1) : ℕ) : ℤ) ∣ a1 := hdG.trans (Int.gcd_dvd_left _ _)
    have hdb1 : ((Nat.gcd R (Int.gcd a1 b1) : ℕ) : ℤ) ∣ b1 := hdG.trans (Int.gcd_dvd_right _ _)
    have hda2 : ((Nat.gcd R (Int.gcd a1 b1) : ℕ) : ℤ) ∣ a2 := by
      have : a2 = a1 - (a1 - a2) := by ring
      rw [this]; exact dvd_sub hda1 (hdR.trans ha)
    have hdb2 : ((Nat.gcd R (Int.gcd a1 b1) : ℕ) : ℤ) ∣ b2 := by
      have : b2 = b1 - (b1 - b2) := by ring
      rw [this]; exact dvd_sub hdb1 (hdR.trans hb)
    exact Int.dvd_coe_gcd hda2 hdb2
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    rw [← Int.natCast_dvd_natCast]
    have hdR : ((Nat.gcd R (Int.gcd a2 b2) : ℕ) : ℤ) ∣ (R : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hdG : ((Nat.gcd R (Int.gcd a2 b2) : ℕ) : ℤ) ∣ (Int.gcd a2 b2 : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hda2 : ((Nat.gcd R (Int.gcd a2 b2) : ℕ) : ℤ) ∣ a2 := hdG.trans (Int.gcd_dvd_left _ _)
    have hdb2 : ((Nat.gcd R (Int.gcd a2 b2) : ℕ) : ℤ) ∣ b2 := hdG.trans (Int.gcd_dvd_right _ _)
    have hda1 : ((Nat.gcd R (Int.gcd a2 b2) : ℕ) : ℤ) ∣ a1 := by
      have : a1 = a2 + (a1 - a2) := by ring
      rw [this]; exact dvd_add hda2 (hdR.trans ha)
    have hdb1 : ((Nat.gcd R (Int.gcd a2 b2) : ℕ) : ℤ) ∣ b1 := by
      have : b1 = b2 + (b1 - b2) := by ring
      rw [this]; exact dvd_add hdb2 (hdR.trans hb)
    exact Int.dvd_coe_gcd hda1 hdb1

lemma liftVec_mem_admissibleClasses_iff {cd : ChartData} (h : cd.Valid)
    {d g0 : ℕ} (hd : 0 < d) (hg0 : 0 < g0) {s t : ℤ} (hcop : IsCoprime s t)
    (hgcd_dvd : Int.gcd (cd.xOrigR s t) (cd.yOrigR s t) ∣ cd.resTot) :
    SphericalPoints.liftVec (ZMod (cd.period d g0)) (s, t) ∈ cd.admissibleClasses d g0 ↔
      Int.gcd (cd.xOrigR s t) (cd.yOrigR s t) = g0 ∧
      (((g0 * d : ℕ) : ℤ) ^ 3) ∣ cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) := by
  let M := cd.period d g0
  have hM : 0 < M := cd.period_pos h hd hg0
  have : NeZero M := ⟨hM.ne'⟩
  let z := SphericalPoints.liftVec (ZMod M) (s, t)
  rw [cd.mem_admissibleClasses_iff h hd hg0 z]
  have hz_cop : IsCoprime z.1 z.2 := hcop.map (Int.castRingHom (ZMod M))
  have hs_mod : ((z.1.val : ℤ) : ZMod M) = (s : ZMod M) := by
    dsimp [z, SphericalPoints.liftVec]; simp
  have ht_mod : ((z.2.val : ℤ) : ZMod M) = (t : ZMod M) := by
    dsimp [z, SphericalPoints.liftVec]; simp
  have hx_mod :
      ((cd.xOrigR s t : ℤ) : ZMod M) =
      ((cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ) : ℤ) : ZMod M) := by
    have hm1 := cd.map_xOrigR (Int.castRingHom (ZMod M)) s t
    have hm2 := cd.map_xOrigR (Int.castRingHom (ZMod M)) (z.1.val : ℤ) (z.2.val : ℤ)
    simp only [Int.coe_castRingHom] at hm1 hm2
    rw [hm1, hm2, hs_mod, ht_mod]
  have hy_mod :
      ((cd.yOrigR s t : ℤ) : ZMod M) =
      ((cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ) : ℤ) : ZMod M) := by
    have hm1 := cd.map_yOrigR (Int.castRingHom (ZMod M)) s t
    have hm2 := cd.map_yOrigR (Int.castRingHom (ZMod M)) (z.1.val : ℤ) (z.2.val : ℤ)
    simp only [Int.coe_castRingHom] at hm1 hm2
    rw [hm1, hm2, hs_mod, ht_mod]
  have hdx_M : (M : ℤ) ∣ (cd.xOrigR s t - cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hx_mod, sub_self]
  have hdy_M : (M : ℤ) ∣ (cd.yOrigR s t - cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hy_mod, sub_self]
  have hR_dvd_M : (cd.resTot : ℤ) ∣ (M : ℤ) := by
    dsimp only [M]; rw [cd.period_eq]
    exact Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right _ _)
  have hC_dvd_M : (((g0 * d : ℕ) : ℤ) ^ 3) ∣ (M : ℤ) := by
    dsimp only [M]; rw [cd.period_eq, ← Nat.cast_pow]
    exact Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left _ _)
  have hgcd_eq :
      Nat.gcd cd.resTot (Int.gcd (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ))
        (cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ))) =
      Int.gcd (cd.xOrigR s t) (cd.yOrigR s t) := by
    rw [← nat_gcd_mod_congr (hR_dvd_M.trans hdx_M) (hR_dvd_M.trans hdy_M)]
    exact Nat.gcd_eq_right hgcd_dvd
  have hf_mod :
      ((cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) : ℤ) : ZMod M) =
      ((cd.F.eval (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ),
        cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ)) : ℤ) : ZMod M) := by
    dsimp only [BinaryCubic.eval]
    push_cast
    rw [hx_mod, hy_mod]
  have hdf_C : (((g0 * d : ℕ) : ℤ) ^ 3) ∣
      (cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) -
        cd.F.eval (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ),
          cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ))) :=
    hC_dvd_M.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
      (by rw [Int.cast_sub, hf_mod, sub_self]))
  have hdvd_iff :
      (((g0 * d : ℕ) : ℤ) ^ 3) ∣
        cd.F.eval (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ),
          cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ)) ↔
      (((g0 * d : ℕ) : ℤ) ^ 3) ∣ cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) := by
    constructor <;> intro hdvd
    · have : cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) =
          cd.F.eval (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ),
            cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ)) +
          (cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) -
            cd.F.eval (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ),
              cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ))) := by ring
      rw [this]; exact dvd_add hdvd hdf_C
    · have : cd.F.eval (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ),
            cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ)) =
          cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) -
          (cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) -
            cd.F.eval (cd.xOrigR (z.1.val : ℤ) (z.2.val : ℤ),
              cd.yOrigR (z.1.val : ℤ) (z.2.val : ℤ))) := by ring
      rw [this]; exact dvd_sub hdvd hdf_C
  rw [and_iff_right hz_cop, hgcd_eq, hdvd_iff]

end ChartData
namespace ChartData

/-- Canonical primitive projection `(X₀ / gcd(X₀, Y₀), Y₀ / gcd(X₀, Y₀))` of `(s, t)`. -/
def projPoint (cd : ChartData) (s t : ℤ) : ℤ × ℤ :=
  let X0 := cd.xOrigR s t
  let Y0 := cd.yOrigR s t
  let g0 : ℤ := Int.gcd X0 Y0
  (X0 / g0, Y0 / g0)

lemma projPoint_coprime_and_mul {cd : ChartData} {s t : ℤ}
    (hne : cd.xOrigR s t ≠ 0 ∨ cd.yOrigR s t ≠ 0) :
    let g0 := Int.gcd (cd.xOrigR s t) (cd.yOrigR s t)
    let p := cd.projPoint s t
    0 < g0 ∧ IsCoprime p.1 p.2 ∧
      cd.xOrigR s t = (g0 : ℤ) * p.1 ∧ cd.yOrigR s t = (g0 : ℤ) * p.2 := by
  let X0 := cd.xOrigR s t
  let Y0 := cd.yOrigR s t
  let g0 := Int.gcd X0 Y0
  have hg0_pos : 0 < g0 := by
    unfold g0 Int.gcd
    rcases hne with hx | hy
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hx)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hy)
  let p := cd.projPoint s t
  have hx_eq : X0 = (g0 : ℤ) * p.1 :=
    (Int.mul_ediv_cancel' (Int.gcd_dvd_left X0 Y0)).symm
  have hy_eq : Y0 = (g0 : ℤ) * p.2 :=
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right X0 Y0)).symm
  have hcop : IsCoprime p.1 p.2 := by
    refine ⟨Int.gcdA X0 Y0, Int.gcdB X0 Y0, ?_⟩
    have hbez := Int.gcd_eq_gcd_ab X0 Y0
    have hg0_z : (g0 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg0_pos.ne'
    apply mul_left_cancel₀ hg0_z
    calc (g0 : ℤ) * (Int.gcdA X0 Y0 * p.1 + Int.gcdB X0 Y0 * p.2)
      _ = ((g0 : ℤ) * p.1) * Int.gcdA X0 Y0 + ((g0 : ℤ) * p.2) * Int.gcdB X0 Y0 := by ring
      _ = X0 * Int.gcdA X0 Y0 + Y0 * Int.gcdB X0 Y0 := by rw [← hx_eq, ← hy_eq]
      _ = (g0 : ℤ) * 1 := by rw [← hbez, mul_one]
  exact ⟨hg0_pos, hcop, hx_eq, hy_eq⟩

/-- Exact characterization of when a primitive pair `(s, t)` on `cd` projects into `stratum F B d`. -/
theorem chart_hits_stratum_iff {cd : ChartData} (h : cd.Valid)
    {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 1 ≤ B) {s t : ℤ} (hcop : IsCoprime s t)
    (hgcd_dvd : Int.gcd (cd.xOrigR s t) (cd.yOrigR s t) ∣ cd.resTot) :
    let X0 := cd.xOrigR s t
    let Y0 := cd.yOrigR s t
    let g0 := Int.gcd X0 Y0
    (0 < cd.F.eval (X0, Y0) ∧ cd.projPoint s t ∈ stratum cd.F B d) ↔
      (Squarefree d ∧
        natSqfree (g0 * d) = natSqfree (cd.g.norm3 cd.α).natAbs ∧
        g0 ∈ cd.resTot.divisors ∧
        SphericalPoints.liftVec (ZMod (cd.period d g0)) (s, t) ∈ cd.admissibleClasses d g0 ∧
        0 < cd.F.eval (X0, Y0) ∧
        |(X0 : ℝ)| ≤ (g0 : ℝ) * B ∧ |(Y0 : ℝ)| ≤ (g0 : ℝ) * B) := by
  let X0 := cd.xOrigR s t
  let Y0 := cd.yOrigR s t
  let g0 := Int.gcd X0 Y0
  let p := cd.projPoint s t
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  constructor
  · rintro ⟨hf_pos, hp_str⟩
    change 0 < cd.F.eval (X0, Y0) at hf_pos
    have hxy_ne : X0 ≠ 0 ∨ Y0 ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2, cd.F.eval_zero] at hf_pos
      exact lt_irrefl 0 hf_pos
    obtain ⟨hg0_pos, hp_cop, hx_eq, hy_eq⟩ := cd.projPoint_coprime_and_mul hxy_ne
    change X0 = (g0 : ℤ) * p.1 at hx_eq
    change Y0 = (g0 : ℤ) * p.2 at hy_eq
    obtain ⟨hp_posC, hd_eq⟩ := mem_filter.mp hp_str
    obtain ⟨_, hh_le, hfp_pos, hfull⟩ := mem_positiveSquareful.mp hp_posC
    have hsqf_d : Squarefree d := hd_eq ▸ resRoot_squarefree (cd.F.eval p).natAbs
    let N_val : ℕ := (cd.F.eval p).natAbs
    have hN_pos : 0 < N_val := Int.natAbs_pos.mpr hfp_pos.ne'
    have hN_cast : (N_val : ℤ) = cd.F.eval p := Int.natAbs_of_nonneg hfp_pos.le
    let u : ℕ := Campana.root 2 N_val
    have hu_pos : 0 < u := Campana.root_pos 2 N_val
    have hdecomp : d ^ 3 * u ^ 2 = N_val := by
      rw [← hd_eq]; exact decompose_squareful hN_pos hfull
    have hF_scale : cd.F.eval (X0, Y0) = (g0 : ℤ) ^ 3 * cd.F.eval p := by
      rw [hx_eq, hy_eq]
      exact cd.F.eval_smul (g0 : ℤ) p
    have hchart := cd.eval_chart h s t
    change cd.F.eval (X0, Y0) =
      cd.F'.c3 ^ 4 * cd.g.norm3 cd.α * (cd.g.norm3 (cd.zR s t)) ^ 2 at hchart
    have hnz_ne : cd.g.norm3 (cd.zR s t) ≠ 0 := by
      intro hz0; rw [hz0, zero_pow (by decide), mul_zero] at hchart; exact hf_pos.ne' hchart
    let Wz : ℕ := cd.F'.c3.natAbs ^ 2 * (cd.g.norm3 (cd.zR s t)).natAbs
    have hWz_pos : 0 < Wz :=
      mul_pos (pow_pos (Int.natAbs_pos.mpr h.hc3.ne') 2) (Int.natAbs_pos.mpr hnz_ne)
    let Nα : ℕ := (cd.g.norm3 cd.α).natAbs
    have hNα_pos : 0 < Nα := Int.natAbs_pos.mpr h.hα.ne'
    have hnat_eq : (g0 * d) ^ 3 * u ^ 2 = Nα * Wz ^ 2 := by
      have hZ : (((g0 * d) ^ 3 * u ^ 2 : ℕ) : ℤ) = ((Nα * Wz ^ 2 : ℕ) : ℤ) := by
        have h1 : (((g0 * d) ^ 3 * u ^ 2 : ℕ) : ℤ) = (g0 : ℤ) ^ 3 * ((d ^ 3 * u ^ 2 : ℕ) : ℤ) := by
          push_cast; ring
        rw [h1, hdecomp, hN_cast, ← hF_scale, hchart]
        dsimp [Nα, Wz]
        push_cast
        rw [abs_of_pos h.hc3, abs_of_pos h.hα, mul_pow, sq_abs]
        ring
      exact Int.ofNat.inj hZ
    have hsqf_eq : natSqfree (g0 * d) = natSqfree Nα := by
      calc natSqfree (g0 * d)
        _ = natSqfree ((g0 * d) ^ 3 * u ^ 2) := (natSqfree_cube_mul_sq (mul_pos hg0_pos hd_pos) hu_pos).symm
        _ = natSqfree (Nα * Wz ^ 2) := by rw [hnat_eq]
        _ = natSqfree Nα := natSqfree_mul_sq_right hNα_pos hWz_pos
    have hg0_div : g0 ∈ cd.resTot.divisors :=
      Nat.mem_divisors.mpr ⟨hgcd_dvd, (cd.resTot_pos h).ne'⟩
    have hdvd_F : (((g0 * d : ℕ) : ℤ) ^ 3) ∣ cd.F.eval (X0, Y0) := by
      refine ⟨(u : ℤ) ^ 2, ?_⟩
      rw [hF_scale, ← hN_cast, ← hdecomp]
      push_cast; ring
    have hadm : SphericalPoints.liftVec (ZMod (cd.period d g0)) (s, t) ∈ cd.admissibleClasses d g0 :=
      (cd.liftVec_mem_admissibleClasses_iff h hd_pos hg0_pos hcop hgcd_dvd).mpr ⟨rfl, hdvd_F⟩
    have hp1_le : |(p.1 : ℝ)| ≤ B := by
      have h1 : (p.1.natAbs : ℝ) ≤ (height p : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact h1.trans hh_le
    have hp2_le : |(p.2 : ℝ)| ≤ B := by
      have h2 : (p.2.natAbs : ℝ) ≤ (height p : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact h2.trans hh_le
    have hx_le : |(X0 : ℝ)| ≤ (g0 : ℝ) * B := by
      have hcast : (X0 : ℝ) = (g0 : ℝ) * (p.1 : ℝ) := by exact_mod_cast hx_eq
      rw [hcast, abs_mul, abs_of_nonneg (Nat.cast_nonneg g0)]
      exact mul_le_mul_of_nonneg_left hp1_le (Nat.cast_nonneg g0)
    have hy_le : |(Y0 : ℝ)| ≤ (g0 : ℝ) * B := by
      have hcast : (Y0 : ℝ) = (g0 : ℝ) * (p.2 : ℝ) := by exact_mod_cast hy_eq
      rw [hcast, abs_mul, abs_of_nonneg (Nat.cast_nonneg g0)]
      exact mul_le_mul_of_nonneg_left hp2_le (Nat.cast_nonneg g0)
    exact ⟨hsqf_d, hsqf_eq, hg0_div, hadm, hf_pos, hx_le, hy_le⟩
  · rintro ⟨hsqf_d, hsqf_eq, hg0_div, hadm, hf_pos, hx_le, hy_le⟩
    change 0 < cd.F.eval (X0, Y0) at hf_pos
    refine ⟨hf_pos, ?_⟩
    have hxy_ne : X0 ≠ 0 ∨ Y0 ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2, cd.F.eval_zero] at hf_pos
      exact lt_irrefl 0 hf_pos
    obtain ⟨hg0_pos, hp_cop, hx_eq, hy_eq⟩ := cd.projPoint_coprime_and_mul hxy_ne
    change X0 = (g0 : ℤ) * p.1 at hx_eq
    change Y0 = (g0 : ℤ) * p.2 at hy_eq
    obtain ⟨_, hdvd_F⟩ :=
      (cd.liftVec_mem_admissibleClasses_iff h hd_pos hg0_pos hcop hgcd_dvd).mp hadm
    have hF_scale : cd.F.eval (X0, Y0) = (g0 : ℤ) ^ 3 * cd.F.eval p := by
      rw [hx_eq, hy_eq]
      exact cd.F.eval_smul (g0 : ℤ) p
    have hfp_pos : 0 < cd.F.eval p :=
      pos_of_mul_pos_right (hF_scale ▸ hf_pos) (pow_nonneg (Nat.cast_nonneg g0) 3)
    let N_val : ℕ := (cd.F.eval p).natAbs
    have hN_pos : 0 < N_val := Int.natAbs_pos.mpr hfp_pos.ne'
    have hN_cast : (N_val : ℤ) = cd.F.eval p := Int.natAbs_of_nonneg hfp_pos.le
    have hdvd_nat : (g0 * d) ^ 3 ∣ g0 ^ 3 * N_val := by
      have hZ : (((g0 * d) ^ 3 : ℕ) : ℤ) ∣ ((g0 ^ 3 * N_val : ℕ) : ℤ) := by
        push_cast; rwa [hN_cast, ← hF_scale]
      exact Int.natCast_dvd_natCast.mp hZ
    have hd3_dvd : d ^ 3 ∣ N_val := by
      have hmul : g0 ^ 3 * d ^ 3 ∣ g0 ^ 3 * N_val := by
        rwa [show g0 ^ 3 * d ^ 3 = (g0 * d) ^ 3 by ring]
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hg0_pos 3)).mp hmul
    obtain ⟨M_rem, hM_eq⟩ := hd3_dvd
    have hM_pos : 0 < M_rem := by
      refine Nat.pos_of_ne_zero fun hz => ?_
      rw [hz, mul_zero] at hM_eq
      exact hN_pos.ne' hM_eq
    have hchart := cd.eval_chart h s t
    change cd.F.eval (X0, Y0) =
      cd.F'.c3 ^ 4 * cd.g.norm3 cd.α * (cd.g.norm3 (cd.zR s t)) ^ 2 at hchart
    have hnz_ne : cd.g.norm3 (cd.zR s t) ≠ 0 := by
      intro hz0; rw [hz0, zero_pow (by decide), mul_zero] at hchart; exact hf_pos.ne' hchart
    let Wz : ℕ := cd.F'.c3.natAbs ^ 2 * (cd.g.norm3 (cd.zR s t)).natAbs
    have hWz_pos : 0 < Wz :=
      mul_pos (pow_pos (Int.natAbs_pos.mpr h.hc3.ne') 2) (Int.natAbs_pos.mpr hnz_ne)
    let Nα : ℕ := (cd.g.norm3 cd.α).natAbs
    have hNα_pos : 0 < Nα := Int.natAbs_pos.mpr h.hα.ne'
    have hnat_eq : ((g0 * d) * M_rem) * (g0 * d) ^ 2 = Nα * Wz ^ 2 := by
      have hZ : ((((g0 * d) * M_rem) * (g0 * d) ^ 2 : ℕ) : ℤ) = ((Nα * Wz ^ 2 : ℕ) : ℤ) := by
        have h1 : ((((g0 * d) * M_rem) * (g0 * d) ^ 2 : ℕ) : ℤ) =
            (g0 : ℤ) ^ 3 * ((d ^ 3 * M_rem : ℕ) : ℤ) := by push_cast; ring
        rw [h1, ← hM_eq, hN_cast, ← hF_scale, hchart]
        dsimp [Nα, Wz]
        push_cast
        rw [abs_of_pos h.hc3, abs_of_pos h.hα, mul_pow, sq_abs]
        ring
      exact Int.ofNat.inj hZ
    have hsqf_AM : natSqfree ((g0 * d) * M_rem) = natSqfree (g0 * d) := by
      calc natSqfree ((g0 * d) * M_rem)
        _ = natSqfree (((g0 * d) * M_rem) * (g0 * d) ^ 2) :=
              (natSqfree_mul_sq_right (mul_pos (mul_pos hg0_pos hd_pos) hM_pos)
                (mul_pos hg0_pos hd_pos)).symm
        _ = natSqfree (Nα * Wz ^ 2) := by rw [hnat_eq]
        _ = natSqfree Nα := natSqfree_mul_sq_right hNα_pos hWz_pos
        _ = natSqfree (g0 * d) := hsqf_eq.symm
    have hM_sq : M_rem = (natSqroot M_rem) ^ 2 :=
      natSqfree_eq_imp_sq (mul_pos hg0_pos hd_pos) hM_pos hsqf_AM
    obtain ⟨hfull, hres⟩ :=
      full_and_resRoot_of_cube_mul_sq hsqf_d (natSqroot_pos M_rem)
        (hM_eq.trans (congrArg (d ^ 3 * ·) hM_sq))
    have hh_le : (height p : ℝ) ≤ B := by
      have hg0_rpos : (0 : ℝ) < (g0 : ℝ) := Nat.cast_pos.mpr hg0_pos
      have hp1_le : (p.1.natAbs : ℝ) ≤ B := by
        have hcast : (X0 : ℝ) = (g0 : ℝ) * (p.1 : ℝ) := by exact_mod_cast hx_eq
        rw [hcast, abs_mul, abs_of_pos hg0_rpos] at hx_le
        have h1 : |(p.1 : ℝ)| ≤ B := le_of_mul_le_mul_left hx_le hg0_rpos
        rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h1
      have hp2_le : (p.2.natAbs : ℝ) ≤ B := by
        have hcast : (Y0 : ℝ) = (g0 : ℝ) * (p.2 : ℝ) := by exact_mod_cast hy_eq
        rw [hcast, abs_mul, abs_of_pos hg0_rpos] at hy_le
        have h2 : |(p.2 : ℝ)| ≤ B := le_of_mul_le_mul_left hy_le hg0_rpos
        rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h2
      unfold height
      rw [Nat.cast_max]
      exact max_le hp1_le hp2_le
    exact mem_filter.mpr ⟨mem_positiveSquareful.mpr ⟨hp_cop, hh_le, hfp_pos, hfull⟩, hres⟩

end ChartData


/-! ## Canonical antipodal helpers, odd-degree norm square-class cancellation, and `dedupList` -/

private lemma isCoprime_neg_neg {s t : ℤ} (h : IsCoprime s t) : IsCoprime (-s) (-t) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨-u, -v, by linear_combination huv⟩

private lemma not_isCanonical_and_neg (p : ℤ × ℤ) :
    ¬ (IsCanonical p ∧ IsCanonical (-p.1, -p.2)) := by
  rintro ⟨⟨_, hp⟩, ⟨_, hn⟩⟩
  dsimp at hn
  rcases hp with hp2 | ⟨hp0, hp1⟩ <;> rcases hn with hn2 | ⟨hn0, hn1⟩ <;> omega

private lemma isCanonical_or_neg {s t : ℤ} (hcop : IsCoprime s t) :
    IsCanonical (s, t) ∨ IsCanonical (-s, -t) := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact Or.inr ⟨isCoprime_neg_neg hcop, Or.inl (by dsimp; omega)⟩
  · have hu : IsUnit s := isCoprime_zero_right.mp hcop
    rcases Int.isUnit_iff.mp hu with rfl | rfl
    · exact Or.inl ⟨hcop, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨isCoprime_neg_neg hcop, Or.inr ⟨by dsimp, by dsimp⟩⟩
  · exact Or.inl ⟨hcop, Or.inl hgt⟩

/-- Canonical antipodal representative `(s, t)` or `(-s, -t)` of a coprime pair. -/
private def toCanonicalPair (p : ℤ × ℤ) : ℤ × ℤ :=
  if IsCanonical p then p else (-p.1, -p.2)

private lemma toCanonicalPair_spec {s t : ℤ} (hcop : IsCoprime s t) :
    let c := toCanonicalPair (s, t)
    IsCanonical c ∧ ((c.1 = s ∧ c.2 = t) ∨ (c.1 = -s ∧ c.2 = -t)) := by
  dsimp only [toCanonicalPair]
  split_ifs with hcan
  · exact ⟨hcan, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨(isCanonical_or_neg hcop).resolve_left hcan, Or.inr ⟨rfl, rfl⟩⟩

private lemma coprime_pos_prop_eq {p q : ℤ × ℤ} {a b : ℤ}
    (hp : IsCoprime p.1 p.2) (hq : IsCoprime q.1 q.2)
    (ha : 0 < a) (hb : 0 < b)
    (h1 : a * p.1 = b * q.1) (h2 : a * p.2 = b * q.2) :
    a = b ∧ p = q := by
  obtain ⟨up, vp, huvp⟩ := hp
  obtain ⟨uq, vq, huvq⟩ := hq
  have hab_dvd : a ∣ b := ⟨uq * p.1 + vq * p.2, by
    calc b = b * (uq * q.1 + vq * q.2) := by rw [huvq, mul_one]
      _ = uq * (b * q.1) + vq * (b * q.2) := by ring
      _ = uq * (a * p.1) + vq * (a * p.2) := by rw [← h1, ← h2]
      _ = a * (uq * p.1 + vq * p.2) := by ring⟩
  have hba_dvd : b ∣ a := ⟨up * q.1 + vp * q.2, by
    calc a = a * (up * p.1 + vp * p.2) := by rw [huvp, mul_one]
      _ = up * (a * p.1) + vp * (a * p.2) := by ring
      _ = up * (b * q.1) + vp * (b * q.2) := by rw [h1, h2]
      _ = b * (up * q.1 + vp * q.2) := by ring⟩
  have hab_nat : a.natAbs = b.natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hab_dvd) (Int.natAbs_dvd_natAbs.mpr hba_dvd)
  have hab : a = b := by
    rw [← Int.natAbs_of_nonneg ha.le, ← Int.natAbs_of_nonneg hb.le, hab_nat]
  subst hab
  exact ⟨rfl, Prod.ext (mul_left_cancel₀ ha.ne' h1) (mul_left_cancel₀ ha.ne' h2)⟩

private lemma nzSlot_smul_neg_one (e : Vec3 ℤ) : (e.smul (-1)).nzSlot = e.nzSlot := by
  have hx : (-1 : ℤ) * e.x ≠ 0 ↔ e.x ≠ 0 := by omega
  have hy : (-1 : ℤ) * e.y ≠ 0 ↔ e.y ≠ 0 := by omega
  unfold Vec3.nzSlot Vec3.smul
  simp only [hx, hy]

private lemma coord_smul_neg_one (e : Vec3 ℤ) (i : Slot) :
    (e.smul (-1)).coord i = -(e.coord i) := by
  cases i <;> (dsimp [Vec3.coord, Vec3.smul]; ring)

/-- List deduplication modulo a decidable equivalence relation `r`. -/
private def dedupList {α : Type*} (r : α → α → Prop) [DecidableRel r] : List α → List α
  | [] => []
  | x :: xs =>
      let ys := dedupList r xs
      if ∃ y ∈ ys, r x y then ys else x :: ys

private lemma dedupList_sub {α : Type*} (r : α → α → Prop) [DecidableRel r] :
    ∀ {l : List α} {x : α}, x ∈ dedupList r l → x ∈ l
  | [], _, h => by simp [dedupList] at h
  | a :: xs, x, h => by
      dsimp only [dedupList] at h
      split_ifs at h with hex
      · exact List.mem_cons_of_mem a (dedupList_sub r h)
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (dedupList_sub r hxs)

private lemma dedupList_pairwise {α : Type*} (r : α → α → Prop) [DecidableRel r] :
    ∀ (l : List α), List.Pairwise (fun a b => ¬ r a b) (dedupList r l)
  | [] => List.Pairwise.nil
  | a :: xs => by
      dsimp only [dedupList]
      split_ifs with hex
      · exact dedupList_pairwise r xs
      · refine List.Pairwise.cons ?_ (dedupList_pairwise r xs)
        intro y hy hry
        exact hex ⟨y, hy, hry⟩

private lemma pairwise_symm_ne {α : Type*} {s : α → α → Prop}
    (hsym : ∀ {a b}, s a b → s b a) :
    ∀ {l : List α}, List.Pairwise s l → ∀ {x y}, x ∈ l → y ∈ l → x ≠ y → s x y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: xs, List.Pairwise.cons ha hxs, x, y, hx, hy, hne => by
      rcases List.mem_cons.mp hx with rfl | hx' <;>
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (hne rfl).elim
      · exact ha y hy'
      · exact hsym (ha x hx')
      · exact pairwise_symm_ne hsym hxs hx' hy' hne

private lemma dedupList_exists_equiv {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (hrefl : ∀ x, r x x) :
    ∀ {l : List α} {x : α}, x ∈ l → ∃ y ∈ dedupList r l, r x y
  | [], _, h => by simp at h
  | a :: xs, x, h => by
      dsimp only [dedupList]
      rcases List.mem_cons.mp h with rfl | hxs
      · split_ifs with hex
        · exact hex
        · exact ⟨x, List.mem_cons_self, hrefl x⟩
      · obtain ⟨y, hy, hxy⟩ := dedupList_exists_equiv r hrefl hxs
        split_ifs with hex
        · exact ⟨y, hy, hxy⟩
        · exact ⟨y, List.mem_cons_of_mem a hy, hxy⟩

/-- Normal form for `g.ProjSqEquiv α γ`: produces `z_ref : Vec3 ℤ` and
`0 < C_ref` with `g.mul3 α (g.mul3 z_ref z_ref) = γ.smul (C_ref : ℤ)`. -/
private lemma projSqEquiv_normal_form {g : CubicSpec} {α γ : Vec3 ℤ}
    (heq : g.ProjSqEquiv α γ) :
    ∃ (z_ref : Vec3 ℤ) (C_ref : ℕ), 0 < C_ref ∧ g.norm3 z_ref ≠ 0 ∧
      g.mul3 α (g.mul3 z_ref z_ref) = γ.smul (C_ref : ℤ) := by
  obtain ⟨c1, c2, hc1, hc2, u, m, hm, hu_norm, hsq⟩ := heq
  let z_ref : Vec3 ℤ := u.smul (c1 : ℤ)
  let C_ref : ℕ := c1 * c2 * m.natAbs ^ 2
  have hC_pos : 0 < C_ref :=
    mul_pos (mul_pos hc1 hc2) (pow_pos (Int.natAbs_pos.mpr hm) 2)
  have hz_norm : g.norm3 z_ref ≠ 0 := by
    rw [g.norm3_smul]
    exact mul_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hc1.ne')) hu_norm
  have hmul : g.mul3 α (g.mul3 z_ref z_ref) = γ.smul (C_ref : ℤ) := by
    have h1 : g.mul3 α (g.mul3 z_ref z_ref) =
        (g.mul3 (α.smul (c1 : ℤ)) (g.mul3 u u)).smul (c1 : ℤ) := by
      dsimp only [z_ref]
      simp only [g.mul3_smul_left, g.mul3_smul_right]
    rw [h1, ← hsq]
    ext <;> (dsimp [C_ref, Vec3.smul]; push_cast; rw [sq_abs]; ring)
  exact ⟨z_ref, C_ref, hC_pos, hz_norm, hmul⟩

/-- Odd-degree norm cancellation: if `(g.mul3 z1 z1).smul (C1 : ℤ) = (g.mul3 z0 z0).smul (C2 : ℤ)`
with `0 < C1`, `0 < C2`, `g.norm3 z1 ≠ 0`, `g.norm3 z0 ≠ 0`, and `g.discr ≠ 0`, then `z1` is
projectively collinear with `g.mul3 e z0` for some `e ∈ g.mu2Finset`. -/
private lemma exists_mu2_collinear_of_sq_prop {g : CubicSpec} (hg : g.discr ≠ 0)
    {z1 z0 : Vec3 ℤ} {C1 C2 : ℕ} (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hz1 : g.norm3 z1 ≠ 0) (hz0 : g.norm3 z0 ≠ 0)
    (heq : (g.mul3 z1 z1).smul (C1 : ℤ) = (g.mul3 z0 z0).smul (C2 : ℤ)) :
    ∃ (e : Vec3 ℤ) (a b : ℤ), e ∈ g.mu2Finset ∧ a ≠ 0 ∧ b ≠ 0 ∧
      (g.mul3 e z0).smul a = z1.smul b := by
  have hnorm := congrArg g.norm3 heq
  rw [g.norm3_smul, g.norm3_smul, g.norm3_mul3, g.norm3_mul3] at hnorm
  have hnat : C1 ^ 3 * (g.norm3 z1).natAbs ^ 2 = C2 ^ 3 * (g.norm3 z0).natAbs ^ 2 := by
    have hZ : ((C1 ^ 3 * (g.norm3 z1).natAbs ^ 2 : ℕ) : ℤ) =
        ((C2 ^ 3 * (g.norm3 z0).natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs, sq_abs]; linear_combination hnorm
    exact Int.ofNat.inj hZ
  have hsqf : natSqfree C1 = natSqfree C2 := by
    calc natSqfree C1
      _ = natSqfree (C1 ^ 3 * (g.norm3 z1).natAbs ^ 2) :=
            (natSqfree_cube_mul_sq hC1 (Int.natAbs_pos.mpr hz1)).symm
      _ = natSqfree (C2 ^ 3 * (g.norm3 z0).natAbs ^ 2) := by rw [hnat]
      _ = natSqfree C2 := natSqfree_cube_mul_sq hC2 (Int.natAbs_pos.mpr hz0)
  let m0 : ℕ := natSqfree C1 * natSqroot C1 * natSqroot C2
  have hm0_pos : 0 < m0 :=
    mul_pos (mul_pos (natSqfree_pos C1) (natSqroot_pos C1)) (natSqroot_pos C2)
  have hC12_sq : C1 * C2 = m0 ^ 2 := by
    have h1 := (natSqfree_mul_sq hC1).symm
    have h2 := (natSqfree_mul_sq hC2).symm
    rw [← hsqf] at h2
    calc C1 * C2
      _ = (natSqfree C1 * natSqroot C1 ^ 2) * (natSqfree C1 * natSqroot C2 ^ 2) := by
            rw [← h1, ← h2]
      _ = m0 ^ 2 := by dsimp [m0]; ring
  let U : Vec3 ℤ := g.mul3 (z1.smul (C1 : ℤ)) (g.adj3 z0)
  let M_den : ℤ := (m0 : ℤ) * g.norm3 z0
  have hM_ne : M_den ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm0_pos.ne') hz0
  have hU_sq : g.mul3 U U = ⟨M_den ^ 2, 0, 0⟩ := by
    have h1 : g.mul3 (z1.smul (C1 : ℤ)) (z1.smul (C1 : ℤ)) =
        (g.mul3 z0 z0).smul ((m0 : ℤ) ^ 2) := by
      calc g.mul3 (z1.smul (C1 : ℤ)) (z1.smul (C1 : ℤ))
        _ = ((g.mul3 z1 z1).smul (C1 : ℤ)).smul (C1 : ℤ) := by
              rw [g.mul3_smul_left, g.mul3_smul_right]
        _ = ((g.mul3 z0 z0).smul (C2 : ℤ)).smul (C1 : ℤ) := by rw [heq]
        _ = (g.mul3 z0 z0).smul (((C1 * C2 : ℕ) : ℤ)) := by
              rw [Nat.cast_mul]
              ext <;> (dsimp [Vec3.smul]; ring)
        _ = (g.mul3 z0 z0).smul ((m0 : ℤ) ^ 2) := by rw [hC12_sq, Nat.cast_pow]
    have hrew : g.mul3 U U =
        g.mul3 (g.mul3 (z1.smul (C1 : ℤ)) (z1.smul (C1 : ℤ)))
          (g.mul3 (g.adj3 z0) (g.adj3 z0)) := by
      dsimp only [U]
      ext <;> (dsimp [CubicSpec.mul3]; ring)
    rw [hrew, h1, g.mul3_smul_left]
    have hadj_sq : g.mul3 (g.mul3 z0 z0) (g.mul3 (g.adj3 z0) (g.adj3 z0)) =
        ⟨(g.norm3 z0) ^ 2, 0, 0⟩ := by
      have hmid : g.mul3 (g.mul3 z0 z0) (g.mul3 (g.adj3 z0) (g.adj3 z0)) =
          g.mul3 (g.mul3 z0 (g.adj3 z0)) (g.mul3 z0 (g.adj3 z0)) := by
        ext <;> (dsimp [CubicSpec.mul3]; ring)
      rw [hmid, g.mul3_adj3]
      ext <;> (dsimp [CubicSpec.mul3]; ring)
    rw [hadj_sq]
    ext <;> (dsimp [Vec3.smul, M_den]; ring)
  obtain ⟨e, he_mem, he_smul⟩ := g.lift_mu2_integral hg hM_ne hU_sq
  refine ⟨e, M_den, (C1 : ℤ) * g.norm3 z0 * g.discr, he_mem, hM_ne,
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hC1.ne') hz0) hg, ?_⟩
  calc (g.mul3 e z0).smul M_den
    _ = g.mul3 (e.smul M_den) z0 := (g.mul3_smul_left M_den e z0).symm
    _ = g.mul3 (U.smul g.discr) z0 := by rw [he_smul]
    _ = (g.mul3 U z0).smul g.discr := g.mul3_smul_left g.discr U z0
    _ = (g.mul3 (z1.smul (C1 : ℤ)) (g.mul3 z0 (g.adj3 z0))).smul g.discr := by
          dsimp only [U]; rw [g.mul3_assoc, g.mul3_comm (g.adj3 z0) z0]
    _ = (g.mul3 ⟨g.norm3 z0, 0, 0⟩ (z1.smul (C1 : ℤ))).smul g.discr := by
          rw [g.mul3_adj3, g.mul3_comm]
    _ = z1.smul ((C1 : ℤ) * g.norm3 z0 * g.discr) := by
          rw [g.mul3_scalar]
          ext <;> (dsimp [Vec3.smul]; ring)

/-! ## Active lattice set on a valid quartic chart and exact `#μ₂(K_g)` fiber theorem -/

namespace ChartData

/-- Uniform polynomial Bézout & archimedean bound package at exponent `k_bez` for `cd`. -/
def BezoutBound (cd : ChartData) (k_bez : ℕ) : Prop :=
  (cd.resTot : ℝ) ≤ (cd.sizeNat : ℝ) ^ (2 * k_bez) ∧
    (∀ {s t : ℤ}, IsCoprime s t → Int.gcd (cd.xOrigR s t) (cd.yOrigR s t) ∣ cd.resTot) ∧
    (∀ {u : ℝ × ℝ} {g0 : ℕ}, g0 ≤ cd.resTot →
      |cd.xOrigR u.1 u.2| ≤ (g0 : ℝ) → |cd.yOrigR u.1 u.2| ≤ (g0 : ℝ) →
        |u.1| ≤ 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez) ∧
        |u.2| ≤ 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez))

def rNat (cd : ChartData) (k_bez : ℕ) : ℕ :=
  8 * cd.sizeNat ^ (3 * k_bez)

lemma one_le_rNat (cd : ChartData) (k_bez : ℕ) : 1 ≤ cd.rNat k_bez := by
  have h1 : 1 ≤ cd.sizeNat ^ (3 * k_bez) :=
    one_le_pow₀ (one_le_two.trans cd.two_le_sizeNat)
  unfold rNat; omega

def rDom (cd : ChartData) (k_bez : ℕ) : ℝ :=
  ((cd.rNat k_bez ^ 2 : ℕ) : ℝ)

lemma one_le_rDom (cd : ChartData) (k_bez : ℕ) : 1 ≤ cd.rDom k_bez := by
  unfold rDom
  exact_mod_cast one_le_pow₀ (cd.one_le_rNat k_bez)

lemma rNat_le_rDom (cd : ChartData) (k_bez : ℕ) :
    (cd.rNat k_bez : ℝ) ≤ cd.rDom k_bez := by
  unfold rDom
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (cd.rNat k_bez)

lemma inside_rDom {cd : ChartData} {k_bez : ℕ} (hbez : cd.BezoutBound k_bez)
    {g0 : ℕ} (hg0 : g0 ≤ cd.resTot) (u : ℝ × ℝ)
    (hx : |cd.xOrigR u.1 u.2| ≤ (g0 : ℝ)) (hy : |cd.yOrigR u.1 u.2| ≤ (g0 : ℝ)) :
    |u.1| ≤ cd.rDom k_bez ∧ |u.2| ≤ cd.rDom k_bez := by
  obtain ⟨h1, h2⟩ := hbez.2.2 hg0 hx hy
  have hcast : 8 * (cd.sizeNat : ℝ) ^ (3 * k_bez) = (cd.rNat k_bez : ℝ) := by
    unfold rNat; push_cast; rfl
  rw [hcast] at h1 h2
  exact ⟨h1.trans (cd.rNat_le_rDom k_bez), h2.trans (cd.rNat_le_rDom k_bez)⟩

/-- Total region `SphericalPoints.Region` for divisor `g₀` (defaulting to `g₀ = 0` if `g₀ > resTot`). -/
def regionOf (cd : ChartData) (k_bez : ℕ) (hbez : cd.BezoutBound k_bez) (g0 : ℕ) :
    SphericalPoints.Region :=
  if hg0 : g0 ≤ cd.resTot then
    cd.chartRegion (cd.rDom k_bez) (cd.one_le_rDom k_bez) g0 (cd.inside_rDom hbez hg0)
  else
    cd.chartRegion (cd.rDom k_bez) (cd.one_le_rDom k_bez) 0
      (cd.inside_rDom hbez (Nat.zero_le cd.resTot))

lemma regionOf_eq {cd : ChartData} {k_bez : ℕ} (hbez : cd.BezoutBound k_bez)
    {g0 : ℕ} (hg0 : g0 ≤ cd.resTot) :
    cd.regionOf k_bez hbez g0 =
      cd.chartRegion (cd.rDom k_bez) (cd.one_le_rDom k_bez) g0 (cd.inside_rDom hbez hg0) := by
  unfold regionOf
  simp only [hg0, ↓reduceDIte]

attribute [irreducible] regionOf

lemma mem_primitive_regionOf_iff {cd : ChartData} {k_bez : ℕ}
    (hbez : cd.BezoutBound k_bez) {g0 : ℕ} (hg0 : g0 ≤ cd.resTot) {m : ℕ}
    (z : ZMod m × ZMod m) {B : ℝ} (hB : 0 < B) (u : ℤ × ℤ) :
    u ∈ (cd.regionOf k_bez hbez g0).primitive z (B ^ (1 / 4 : ℝ)) ↔
      IsCoprime u.1 u.2 ∧ SphericalPoints.liftVec (ZMod m) u = z ∧
        0 < cd.F.eval (cd.xOrigR u.1 u.2, cd.yOrigR u.1 u.2) ∧
        |((cd.xOrigR u.1 u.2 : ℤ) : ℝ)| ≤ (g0 : ℝ) * B ∧
        |((cd.yOrigR u.1 u.2 : ℤ) : ℝ)| ≤ (g0 : ℝ) * B := by
  rw [cd.regionOf_eq hbez hg0]
  exact cd.mem_primitive_chartRegion_iff (cd.rDom k_bez) (cd.one_le_rDom k_bez) g0
    (cd.inside_rDom hbez hg0) z hB u

/-- Divisors `g₀ ∣ cd.resTot` compatible with `natSqfree (g₀ * d) = natSqfree |N(α)|`. -/
def validDivisors (cd : ChartData) (d : ℕ) : Finset ℕ :=
  cd.resTot.divisors.filter fun g0 =>
    natSqfree (g0 * d) = natSqfree (cd.g.norm3 cd.α).natAbs

lemma le_resTot_of_mem_validDivisors {cd : ChartData} (h : cd.Valid) {d g0 : ℕ}
    (hg0 : g0 ∈ cd.validDivisors d) : 0 < g0 ∧ g0 ≤ cd.resTot := by
  have hdvd := (Nat.mem_divisors.mp (mem_filter.mp hg0).1).1
  have hpos : 0 < cd.resTot := cd.resTot_pos h
  refine ⟨Nat.pos_of_ne_zero fun hz => ?_, Nat.le_of_dvd hpos hdvd⟩
  rw [hz] at hdvd
  exact hpos.ne' (zero_dvd_iff.mp hdvd)

/-- Active primitive lattice points on `cd` contributing to `stratum cd.F B d`. -/
def activePts (cd : ChartData) (k_bez : ℕ) (hbez : cd.BezoutBound k_bez)
    (d : ℕ) (B : ℝ) : Finset (ℤ × ℤ) :=
  if Squarefree d then
    (cd.validDivisors d).biUnion fun g0 =>
      (cd.admissibleClasses d g0).biUnion fun z =>
        (cd.regionOf k_bez hbez g0).primitive z (B ^ (1 / 4 : ℝ))
  else ∅

private lemma activePts_of_squarefree {cd : ChartData} {k_bez : ℕ}
    (hbez : cd.BezoutBound k_bez) {d : ℕ} (hsqf : Squarefree d) (B : ℝ) :
    cd.activePts k_bez hbez d B =
      (cd.validDivisors d).biUnion fun g0 =>
        (cd.admissibleClasses d g0).biUnion fun z =>
          (cd.regionOf k_bez hbez g0).primitive z (B ^ (1 / 4 : ℝ)) := by
  unfold activePts
  simp only [hsqf, ↓reduceIte]

private lemma activePts_of_not_squarefree {cd : ChartData} {k_bez : ℕ}
    (hbez : cd.BezoutBound k_bez) {d : ℕ} (hsqf : ¬ Squarefree d) (B : ℝ) :
    cd.activePts k_bez hbez d B = ∅ := by
  unfold activePts
  simp only [hsqf, ↓reduceIte]

lemma mem_activePts_iff {cd : ChartData} (h : cd.Valid) {k_bez : ℕ}
    (hbez : cd.BezoutBound k_bez) {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 1 ≤ B) (u : ℤ × ℤ) :
    u ∈ cd.activePts k_bez hbez d B ↔
      IsCoprime u.1 u.2 ∧
        0 < cd.F.eval (cd.xOrigR u.1 u.2, cd.yOrigR u.1 u.2) ∧
        cd.projPoint u.1 u.2 ∈ stratum cd.F B d := by
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  by_cases hsqf : Squarefree d
  · rw [cd.activePts_of_squarefree hbez hsqf B]
    constructor
    · intro hmem
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨g0, hg0_mem, hmem1⟩ := hmem
      rw [Finset.mem_biUnion] at hmem1
      obtain ⟨z, hz_mem, hprim⟩ := hmem1
      obtain ⟨hg0_pos, hg0_le⟩ := cd.le_resTot_of_mem_validDivisors h hg0_mem
      obtain ⟨hcop, hlift_eq, hf_pos, hx_le, hy_le⟩ :=
        (cd.mem_primitive_regionOf_iff hbez hg0_le z hB_pos u).mp hprim
      have hgcd_dvd : Int.gcd (cd.xOrigR u.1 u.2) (cd.yOrigR u.1 u.2) ∣ cd.resTot :=
        hbez.2.1 hcop
      have hadm : SphericalPoints.liftVec (ZMod (cd.period d g0)) u ∈ cd.admissibleClasses d g0 :=
        hlift_eq.symm ▸ hz_mem
      have hgcd_eq : Int.gcd (cd.xOrigR u.1 u.2) (cd.yOrigR u.1 u.2) = g0 :=
        ((cd.liftVec_mem_admissibleClasses_iff h hd_pos hg0_pos hcop hgcd_dvd).mp hadm).1
      obtain ⟨hg0_div, hsqf_eq⟩ := mem_filter.mp hg0_mem
      subst hgcd_eq
      have hhits := (cd.chart_hits_stratum_iff h hd hB hcop hgcd_dvd).mpr
        ⟨hsqf, hsqf_eq, hg0_div, hadm, hf_pos, hx_le, hy_le⟩
      exact ⟨hcop, hhits.1, hhits.2⟩
    · rintro ⟨hcop, hf_pos, hp_str⟩
      have hgcd_dvd : Int.gcd (cd.xOrigR u.1 u.2) (cd.yOrigR u.1 u.2) ∣ cd.resTot :=
        hbez.2.1 hcop
      obtain ⟨_, hsqf_eq, hg0_div, hadm, _, hx_le, hy_le⟩ :=
        (cd.chart_hits_stratum_iff h hd hB hcop hgcd_dvd).mp ⟨hf_pos, hp_str⟩
      let g0 := Int.gcd (cd.xOrigR u.1 u.2) (cd.yOrigR u.1 u.2)
      have hg0_mem : g0 ∈ cd.validDivisors d := mem_filter.mpr ⟨hg0_div, hsqf_eq⟩
      obtain ⟨_, hg0_le⟩ := cd.le_resTot_of_mem_validDivisors h hg0_mem
      let z0 := SphericalPoints.liftVec (ZMod (cd.period d g0)) u
      have hprim : u ∈ (cd.regionOf k_bez hbez g0).primitive z0 (B ^ (1 / 4 : ℝ)) :=
        (cd.mem_primitive_regionOf_iff hbez hg0_le z0 hB_pos u).mpr
          ⟨hcop, rfl, hf_pos, hx_le, hy_le⟩
      rw [Finset.mem_biUnion]
      refine ⟨g0, hg0_mem, ?_⟩
      rw [Finset.mem_biUnion]
      exact ⟨z0, hadm, hprim⟩
  · rw [cd.activePts_of_not_squarefree hbez hsqf B]
    constructor
    · intro hmem; exact (Finset.notMem_empty u hmem).elim
    · rintro ⟨hcop, hf_pos, hp_str⟩
      have hgcd_dvd : Int.gcd (cd.xOrigR u.1 u.2) (cd.yOrigR u.1 u.2) ∣ cd.resTot :=
        hbez.2.1 hcop
      exact (hsqf ((cd.chart_hits_stratum_iff h hd hB hcop hgcd_dvd).mp ⟨hf_pos, hp_str⟩).1).elim

lemma card_activePts_eq_sum {cd : ChartData} (h : cd.Valid) {k_bez : ℕ}
    (hbez : cd.BezoutBound k_bez) {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 1 ≤ B) :
    #(cd.activePts k_bez hbez d B) =
      if Squarefree d then
        ∑ g0 ∈ cd.validDivisors d, ∑ z ∈ cd.admissibleClasses d g0,
          #((cd.regionOf k_bez hbez g0).primitive z (B ^ (1 / 4 : ℝ)))
      else 0 := by
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  unfold activePts
  split_ifs with hsqf
  · rw [card_biUnion]
    · refine sum_congr rfl fun g0 hg0 => card_biUnion fun z1 _ z2 _ hne => ?_
      obtain ⟨_, hg0_le⟩ := cd.le_resTot_of_mem_validDivisors h hg0
      refine Finset.disjoint_left.mpr fun u hu1 hu2 => hne ?_
      have e1 := ((cd.mem_primitive_regionOf_iff hbez hg0_le z1 hB_pos u).mp hu1).2.1
      have e2 := ((cd.mem_primitive_regionOf_iff hbez hg0_le z2 hB_pos u).mp hu2).2.1
      exact e1.symm.trans e2
    · intro g1 hg1 g2 hg2 hne
      obtain ⟨hg1_pos, hg1_le⟩ := cd.le_resTot_of_mem_validDivisors h hg1
      obtain ⟨hg2_pos, hg2_le⟩ := cd.le_resTot_of_mem_validDivisors h hg2
      refine Finset.disjoint_left.mpr fun u hu1 hu2 => hne ?_
      obtain ⟨z1, hz1, hp1⟩ := mem_biUnion.mp hu1
      obtain ⟨z2, hz2, hp2⟩ := mem_biUnion.mp hu2
      obtain ⟨hcop, hl1, _⟩ := (cd.mem_primitive_regionOf_iff hbez hg1_le z1 hB_pos u).mp hp1
      obtain ⟨_, hl2, _⟩ := (cd.mem_primitive_regionOf_iff hbez hg2_le z2 hB_pos u).mp hp2
      have hdvd := hbez.2.1 hcop
      have e1 := ((cd.liftVec_mem_admissibleClasses_iff h hd_pos hg1_pos hcop hdvd).mp
        (hl1.symm ▸ hz1)).1
      have e2 := ((cd.liftVec_mem_admissibleClasses_iff h hd_pos hg2_pos hcop hdvd).mp
        (hl2.symm ▸ hz2)).1
      exact e1.symm.trans e2
  · simp

/-- Target vector `γ(p) = ⟨F'.c₃ · q.1, -q.2, 0⟩` in `K_g` where `q = A⁻¹ · p`. -/
def targetVec (cd : ChartData) (p : ℤ × ℤ) : Vec3 ℤ :=
  let q := cd.A.inv.act p
  ⟨cd.F'.c3 * q.1, -q.2, 0⟩

lemma norm3_targetVec (cd : ChartData) (p : ℤ × ℤ) :
    cd.g.norm3 (cd.targetVec p) = cd.F'.c3 ^ 2 * cd.F.eval p := by
  dsimp only [targetVec, g]
  rw [CubicSpec.norm3_linear cd.F' (cd.A.inv.act p)]
  unfold F'
  rw [cd.F.eval_transform cd.A (cd.A.inv.act p), cd.A.act_inv p]

lemma zR_neg (cd : ChartData) (s t : ℤ) : cd.zR (-s) (-t) = cd.zR s t := by
  rw [cd.zR_int, cd.zR_int]
  exact (cd.g.conicMat cd.α).paramRaw_neg cd.i0 cd.p0 s t

lemma hit_vec_eq {cd : ChartData} (h : cd.Valid) {s t : ℤ} {p : ℤ × ℤ}
    (hf_pos : 0 < cd.F.eval (cd.xOrigR s t, cd.yOrigR s t))
    (hproj : cd.projPoint s t = p) :
    let g0 := Int.gcd (cd.xOrigR s t) (cd.yOrigR s t)
    0 < g0 ∧ cd.g.norm3 (cd.zR s t) ≠ 0 ∧
      (cd.g.mul3 cd.α (cd.g.mul3 (cd.zR s t) (cd.zR s t))).smul (cd.F'.c3 ^ 2) =
        (cd.targetVec p).smul (g0 : ℤ) := by
  let X0 := cd.xOrigR s t
  let Y0 := cd.yOrigR s t
  let g0 := Int.gcd X0 Y0
  have hxy_ne : X0 ≠ 0 ∨ Y0 ≠ 0 := by
    by_contra! h0
    have hz : cd.F.eval (X0, Y0) = 0 := by rw [h0.1, h0.2]; dsimp [BinaryCubic.eval]; ring
    exact hf_pos.ne' hz
  obtain ⟨hg0_pos, _, hx_eq, hy_eq⟩ := cd.projPoint_coprime_and_mul hxy_ne
  rw [hproj] at hx_eq hy_eq
  change X0 = (g0 : ℤ) * p.1 at hx_eq
  change Y0 = (g0 : ℤ) * p.2 at hy_eq
  have hnz_ne : cd.g.norm3 (cd.zR s t) ≠ 0 := by
    have hchart := cd.eval_chart h s t
    intro hz0
    rw [hz0, zero_pow (by decide), mul_zero] at hchart
    omega
  have hinv : cd.A.inv.act (X0, Y0) = (cd.xTildeR s t, cd.yTildeR s t) := by
    change cd.A.inv.act (cd.xOrigR s t, cd.yOrigR s t) = _
    rw [cd.origR_eq_act s t]
    exact cd.A.inv_act (cd.xTildeR s t, cd.yTildeR s t)
  let q := cd.A.inv.act p
  have hxt : cd.xTildeR s t = (g0 : ℤ) * q.1 := by
    have h1 : cd.xTildeR s t = (cd.A.inv.act (X0, Y0)).1 := (congrArg Prod.fst hinv).symm
    rw [h1]; dsimp only [q, SL2Z.act]; rw [hx_eq, hy_eq]; ring
  have hyt : cd.yTildeR s t = (g0 : ℤ) * q.2 := by
    have h2 : cd.yTildeR s t = (cd.A.inv.act (X0, Y0)).2 := (congrArg Prod.snd hinv).symm
    rw [h2]; dsimp only [q, SL2Z.act]; rw [hx_eq, hy_eq]; ring
  refine ⟨hg0_pos, hnz_ne, ?_⟩
  rw [← cd.wR_int]
  have hwz : (cd.wR s t).z = 0 := cd.wR_z_eq_zero h s t
  have hwx : cd.F'.c3 * (cd.wR s t).x = (g0 : ℤ) * q.1 := by
    have h1 : cd.xTildeR s t = cd.F'.c3 * (cd.wR s t).x := by
      dsimp only [xTildeR, chartTilde, wR, g]; simp only [Int.cast_id]
    exact h1.symm.trans hxt
  have hwy : -(cd.F'.c3 ^ 2) * (cd.wR s t).y = (g0 : ℤ) * q.2 := by
    have h2 : cd.yTildeR s t = -(cd.F'.c3 ^ 2) * (cd.wR s t).y := by
      dsimp only [yTildeR, chartTilde, wR, g]; simp only [Int.cast_id]
    exact h2.symm.trans hyt
  refine Vec3.ext ?_ ?_ ?_
  · dsimp only [Vec3.smul, targetVec]
    change cd.F'.c3 ^ 2 * (cd.wR s t).x = (g0 : ℤ) * (cd.F'.c3 * q.1)
    linear_combination cd.F'.c3 * hwx
  · dsimp only [Vec3.smul, targetVec]
    change cd.F'.c3 ^ 2 * (cd.wR s t).y = (g0 : ℤ) * (-q.2)
    linear_combination -hwy
  · dsimp only [Vec3.smul, targetVec]
    rw [hwz, mul_zero, mul_zero]

lemma hit_projSqEquiv {cd : ChartData} (h : cd.Valid) {s t : ℤ} {p : ℤ × ℤ}
    (hf_pos : 0 < cd.F.eval (cd.xOrigR s t, cd.yOrigR s t))
    (hproj : cd.projPoint s t = p) :
    cd.g.ProjSqEquiv cd.α (cd.targetVec p) := by
  obtain ⟨hg0_pos, hnz_ne, hvec⟩ := cd.hit_vec_eq h hf_pos hproj
  let c1 : ℕ := cd.F'.c3.natAbs ^ 2
  have hc1 : 0 < c1 := pow_pos (Int.natAbs_pos.mpr h.hc3.ne') 2
  refine ⟨c1, Int.gcd (cd.xOrigR s t) (cd.yOrigR s t), hc1, hg0_pos,
    cd.zR s t, 1, one_ne_zero, hnz_ne, ?_⟩
  have hc1_cast : (c1 : ℤ) = cd.F'.c3 ^ 2 := by
    dsimp [c1]; push_cast; exact sq_abs cd.F'.c3
  rw [hc1_cast, cd.g.mul3_smul_left, ← hvec]
  ext <;> (dsimp [Vec3.smul]; ring)

private lemma proj_of_collinear {cd : ChartData} (h : cd.Valid)
    {p : ℤ × ℤ} (hp_cop : IsCoprime p.1 p.2) (hfp : 0 < cd.F.eval p)
    {ze : Vec3 ℤ} {K_ref : ℕ} (hK : 0 < K_ref)
    (hze : cd.g.mul3 cd.α (cd.g.mul3 ze ze) = (cd.targetVec p).smul (K_ref : ℤ))
    {s t a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcol : ze.smul a = (cd.zR s t).smul b) :
    0 < cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) ∧ cd.projPoint s t = p := by
  have hw_eq : (cd.wR s t).smul (b ^ 2) = (cd.targetVec p).smul ((K_ref : ℤ) * a ^ 2) := by
    calc (cd.wR s t).smul (b ^ 2)
      _ = cd.g.mul3 cd.α (cd.g.mul3 ((cd.zR s t).smul b) ((cd.zR s t).smul b)) := by
            rw [cd.wR_int]
            ext <;> (dsimp [Vec3.smul, CubicSpec.mul3]; ring)
      _ = cd.g.mul3 cd.α (cd.g.mul3 (ze.smul a) (ze.smul a)) := by rw [← hcol]
      _ = (cd.g.mul3 cd.α (cd.g.mul3 ze ze)).smul (a ^ 2) := by
            ext <;> (dsimp [Vec3.smul, CubicSpec.mul3]; ring)
      _ = (cd.targetVec p).smul ((K_ref : ℤ) * a ^ 2) := by
            rw [hze]; ext <;> (dsimp [Vec3.smul]; ring)
  let q := cd.A.inv.act p
  let M_pos : ℤ := cd.F'.c3 ^ 2 * (K_ref : ℤ) * a ^ 2
  have hM_pos : 0 < M_pos :=
    mul_pos (mul_pos (sq_pos_of_pos h.hc3) (Nat.cast_pos.mpr hK)) (sq_pos_of_ne_zero ha)
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hwx := congrArg Vec3.x hw_eq
  have hwy := congrArg Vec3.y hw_eq
  dsimp only [Vec3.smul, targetVec] at hwx hwy
  have hxt : b ^ 2 * cd.xTildeR s t = M_pos * q.1 := by
    have h1 : cd.xTildeR s t = cd.F'.c3 * (cd.wR s t).x := by
      dsimp only [xTildeR, chartTilde, wR, g]; simp only [Int.cast_id]
    rw [h1]; dsimp only [M_pos, q]; linear_combination cd.F'.c3 * hwx
  have hyt : b ^ 2 * cd.yTildeR s t = M_pos * q.2 := by
    have h2 : cd.yTildeR s t = -(cd.F'.c3 ^ 2) * (cd.wR s t).y := by
      dsimp only [yTildeR, chartTilde, wR, g]; simp only [Int.cast_id]
    rw [h2]; dsimp only [M_pos, q]; linear_combination -(cd.F'.c3 ^ 2) * hwy
  have hact_q : cd.A.act q = p := cd.A.act_inv p
  have hx0_eq : b ^ 2 * cd.xOrigR s t = M_pos * p.1 := by
    have hp1 : cd.A.a * q.1 + cd.A.b * q.2 = p.1 := congrArg Prod.fst hact_q
    have ho1 : cd.xOrigR s t = cd.A.a * cd.xTildeR s t + cd.A.b * cd.yTildeR s t :=
      congrArg Prod.fst (cd.origR_eq_act s t)
    calc b ^ 2 * cd.xOrigR s t
      _ = cd.A.a * (b ^ 2 * cd.xTildeR s t) + cd.A.b * (b ^ 2 * cd.yTildeR s t) := by
            rw [ho1]; ring
      _ = M_pos * (cd.A.a * q.1 + cd.A.b * q.2) := by rw [hxt, hyt]; ring
      _ = M_pos * p.1 := by rw [hp1]
  have hy0_eq : b ^ 2 * cd.yOrigR s t = M_pos * p.2 := by
    have hp2 : cd.A.c * q.1 + cd.A.d * q.2 = p.2 := congrArg Prod.snd hact_q
    have ho2 : cd.yOrigR s t = cd.A.c * cd.xTildeR s t + cd.A.d * cd.yTildeR s t :=
      congrArg Prod.snd (cd.origR_eq_act s t)
    calc b ^ 2 * cd.yOrigR s t
      _ = cd.A.c * (b ^ 2 * cd.xTildeR s t) + cd.A.d * (b ^ 2 * cd.yTildeR s t) := by
            rw [ho2]; ring
      _ = M_pos * (cd.A.c * q.1 + cd.A.d * q.2) := by rw [hxt, hyt]; ring
      _ = M_pos * p.2 := by rw [hp2]
  have hf_pos : 0 < cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) := by
    have hscale : (b ^ 2) ^ 3 * cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) =
        M_pos ^ 3 * cd.F.eval p := by
      rw [← cd.F.eval_smul (b ^ 2), hx0_eq, hy0_eq, cd.F.eval_smul M_pos]
    exact pos_of_mul_pos_right (hscale.symm ▸ mul_pos (pow_pos hM_pos 3) hfp)
      (pow_nonneg hb2_pos.le 3)
  have hxy_ne : cd.xOrigR s t ≠ 0 ∨ cd.yOrigR s t ≠ 0 := by
    by_contra! h0
    have hz : cd.F.eval (cd.xOrigR s t, cd.yOrigR s t) = 0 := by
      rw [h0.1, h0.2]; dsimp [BinaryCubic.eval]; ring
    exact hf_pos.ne' hz
  obtain ⟨hg0_pos, hp'_cop, hx'_eq, hy'_eq⟩ := cd.projPoint_coprime_and_mul hxy_ne
  rw [hx'_eq] at hx0_eq
  rw [hy'_eq] at hy0_eq
  have heq1 : (b ^ 2 * (Int.gcd (cd.xOrigR s t) (cd.yOrigR s t) : ℤ)) * (cd.projPoint s t).1 =
      M_pos * p.1 := by linear_combination hx0_eq
  have heq2 : (b ^ 2 * (Int.gcd (cd.xOrigR s t) (cd.yOrigR s t) : ℤ)) * (cd.projPoint s t).2 =
      M_pos * p.2 := by linear_combination hy0_eq
  have hprop := coprime_pos_prop_eq hp'_cop hp_cop
    (mul_pos hb2_pos (Nat.cast_pos.mpr hg0_pos)) hM_pos heq1 heq2
  exact ⟨hf_pos, hprop.2⟩

private lemma exists_canonical_param {cd : ChartData} (h : cd.Valid)
    {ze : Vec3 ℤ} (hze_ne : ze ≠ 0) (hze_q : (cd.g.conicMat cd.α).quad ze = 0) :
    ∃ c : ℤ × ℤ, IsCanonical c ∧ ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧
      ze.smul a = (cd.zR c.1 c.2).smul b := by
  have hdet : (cd.g.conicMat cd.α).det ≠ 0 := by
    rw [cd.g.det_conicMat]; exact neg_ne_zero.mpr h.hα.ne'
  obtain ⟨s0, t0, a, b, hcop, ha, hb, hcol⟩ :=
    (cd.g.conicMat cd.α).exists_coprime_paramRaw hdet h.hp0_iso h.hi0 hze_ne hze_q
  rw [← cd.zR_int] at hcol
  obtain ⟨hcan, hcases⟩ := toCanonicalPair_spec hcop
  refine ⟨toCanonicalPair (s0, t0), hcan, a, b, ha, hb, ?_⟩
  rcases hcases with ⟨he1, he2⟩ | ⟨he1, he2⟩
  · rwa [he1, he2]
  · rwa [he1, he2, cd.zR_neg]

private lemma canonical_param_unique {cd : ChartData} (h : cd.Valid)
    {ze : Vec3 ℤ} {c1 c2 : ℤ × ℤ} (hc1 : IsCanonical c1) (hc2 : IsCanonical c2)
    {a1 b1 a2 b2 : ℤ} (ha1 : a1 ≠ 0) (hb1 : b1 ≠ 0) (ha2 : a2 ≠ 0) (hb2 : b2 ≠ 0)
    (he1 : ze.smul a1 = (cd.zR c1.1 c1.2).smul b1)
    (he2 : ze.smul a2 = (cd.zR c2.1 c2.2).smul b2) :
    c1 = c2 := by
  have hdet : (cd.g.conicMat cd.α).det ≠ 0 := by
    rw [cd.g.det_conicMat]; exact neg_ne_zero.mpr h.hα.ne'
  have hprop : (cd.zR c1.1 c1.2).smul (b1 * a2) = (cd.zR c2.1 c2.2).smul (b2 * a1) := by
    calc (cd.zR c1.1 c1.2).smul (b1 * a2)
      _ = ((cd.zR c1.1 c1.2).smul b1).smul a2 := by ext <;> (dsimp [Vec3.smul]; ring)
      _ = (ze.smul a1).smul a2 := by rw [← he1]
      _ = (ze.smul a2).smul a1 := by ext <;> (dsimp [Vec3.smul]; ring)
      _ = ((cd.zR c2.1 c2.2).smul b2).smul a1 := by rw [he2]
      _ = (cd.zR c2.1 c2.2).smul (b2 * a1) := by ext <;> (dsimp [Vec3.smul]; ring)
  have hcr : Vec3.cross ((cd.g.conicMat cd.α).paramRaw cd.i0 cd.p0 c1.1 c1.2)
      ((cd.g.conicMat cd.α).paramRaw cd.i0 cd.p0 c2.1 c2.2) = 0 := by
    rw [← cd.zR_int, ← cd.zR_int]
    have hfac : (b1 * a2) * (b2 * a1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hb1 ha2) (mul_ne_zero hb2 ha1)
    have px := congrArg Vec3.x hprop
    have py := congrArg Vec3.y hprop
    have pz := congrArg Vec3.z hprop
    dsimp only [Vec3.smul] at px py pz
    refine Vec3.ext ?_ ?_ ?_
    · apply mul_left_cancel₀ hfac
      dsimp only [Vec3.cross, Vec3.zero_x]
      linear_combination (cd.zR c2.1 c2.2).z * (b2 * a1) * py -
        (cd.zR c2.1 c2.2).y * (b2 * a1) * pz
    · apply mul_left_cancel₀ hfac
      dsimp only [Vec3.cross, Vec3.zero_y]
      linear_combination (cd.zR c2.1 c2.2).x * (b2 * a1) * pz -
        (cd.zR c2.1 c2.2).z * (b2 * a1) * px
    · apply mul_left_cancel₀ hfac
      dsimp only [Vec3.cross, Vec3.zero_z]
      linear_combination (cd.zR c2.1 c2.2).y * (b2 * a1) * px -
        (cd.zR c2.1 c2.2).x * (b2 * a1) * py
  rcases ((cd.g.conicMat cd.α).paramRaw_collinear_iff hdet h.hp0_iso h.hi0 hc1.1 hc2.1).mp hcr with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1.symm h2.symm
  · exfalso
    have hc2_neg : c2 = (-c1.1, -c1.2) := Prod.ext h1 h2
    exact not_isCanonical_and_neg c1 ⟨hc1, hc2_neg ▸ hc2⟩

/-- Exact `#(cd.g.mu2Finset)` fiber cardinality on the unique matching chart `cd` for any
`p ∈ stratum cd.F B d`. -/
theorem card_fiber_eq_mu2 {cd : ChartData} (h : cd.Valid) {k_bez : ℕ}
    (hbez : cd.BezoutBound k_bez) {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 1 ≤ B)
    {p : ℤ × ℤ} (hp : p ∈ stratum cd.F B d)
    (heq : cd.g.ProjSqEquiv cd.α (cd.targetVec p)) :
    #((cd.activePts k_bez hbez d B).filter fun u => cd.projPoint u.1 u.2 = p) =
      #(cd.g.mu2Finset) := by
  obtain ⟨hp_cop, _, hfp_pos, _⟩ := mem_positiveSquareful.mp (mem_filter.mp hp).1
  have hγ_pos : 0 < cd.g.norm3 (cd.targetVec p) := by
    rw [cd.norm3_targetVec]; exact mul_pos (sq_pos_of_pos h.hc3) hfp_pos
  obtain ⟨z_ref, C_ref, hC_pos, hz_norm, hmul_ref⟩ :=
    projSqEquiv_normal_form heq
  let K_ref : ℕ := C_ref * cd.g.discr.natAbs ^ 2
  have hK_pos : 0 < K_ref :=
    mul_pos hC_pos (pow_pos (Int.natAbs_pos.mpr h.hg) 2)
  have hze_prop : ∀ {e : Vec3 ℤ}, e ∈ cd.g.mu2Finset →
      let ze := cd.g.mul3 e z_ref
      cd.g.mul3 cd.α (cd.g.mul3 ze ze) = (cd.targetVec p).smul (K_ref : ℤ) ∧
        ze ≠ 0 ∧ (cd.g.conicMat cd.α).quad ze = 0 := fun {e} he => by
    let ze := cd.g.mul3 e z_ref
    have he_sq := (cd.g.mem_mu2Finset h.hg).mp he
    have hze_sq : cd.g.mul3 ze ze = (cd.g.mul3 z_ref z_ref).smul (cd.g.discr ^ 2) := by
      have hmid : cd.g.mul3 ze ze = cd.g.mul3 (cd.g.mul3 e e) (cd.g.mul3 z_ref z_ref) := by
        dsimp only [ze]; ext <;> (dsimp [CubicSpec.mul3]; ring)
      rw [hmid, he_sq, cd.g.mul3_scalar]
    have hze_eq : cd.g.mul3 cd.α (cd.g.mul3 ze ze) = (cd.targetVec p).smul (K_ref : ℤ) := by
      rw [hze_sq, cd.g.mul3_smul_right, hmul_ref]
      ext <;> (dsimp [K_ref, Vec3.smul]; push_cast; rw [sq_abs]; ring)
    have hze_ne : ze ≠ 0 := by
      intro hz0
      have hn := congrArg cd.g.norm3 hze_eq
      rw [hz0, show cd.g.mul3 (0 : Vec3 ℤ) 0 = 0 by ext <;> simp [CubicSpec.mul3],
        show cd.g.mul3 cd.α 0 = 0 by ext <;> simp [CubicSpec.mul3],
        show cd.g.norm3 (0 : Vec3 ℤ) = 0 by simp [CubicSpec.norm3],
        cd.g.norm3_smul] at hn
      exact mul_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hK_pos.ne')) hγ_pos.ne' hn.symm
    have hze_q : (cd.g.conicMat cd.α).quad ze = 0 := by
      rw [cd.g.quad_conicMat, hze_eq]; rfl
    exact ⟨hze_eq, hze_ne, hze_q⟩
  symm
  let canOf (e : Vec3 ℤ) (he : e ∈ cd.g.mu2Finset) : ℤ × ℤ :=
    (cd.exists_canonical_param h (hze_prop he).2.1 (hze_prop he).2.2).choose
  have canOf_spec : ∀ (e : Vec3 ℤ) (he : e ∈ cd.g.mu2Finset),
      IsCanonical (canOf e he) ∧ ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧
        (cd.g.mul3 e z_ref).smul a = (cd.zR (canOf e he).1 (canOf e he).2).smul b :=
    fun e he => (cd.exists_canonical_param h (hze_prop he).2.1 (hze_prop he).2.2).choose_spec
  let φ (e : Vec3 ℤ) (he : e ∈ cd.g.mu2Finset) : ℤ × ℤ :=
    let c := canOf e he
    if 0 < e.coord e.nzSlot then c else (-c.1, -c.2)
  refine Finset.card_bij φ ?_ ?_ ?_
  · intro e he
    obtain ⟨hcan, a, b, ha, hb, hcol⟩ := canOf_spec e he
    have hcop_φ : IsCoprime (φ e he).1 (φ e he).2 := by
      dsimp only [φ]; split_ifs
      · exact hcan.1
      · exact isCoprime_neg_neg hcan.1
    have hcol_φ : (cd.g.mul3 e z_ref).smul a = (cd.zR (φ e he).1 (φ e he).2).smul b := by
      dsimp only [φ]; split_ifs
      · exact hcol
      · rwa [cd.zR_neg]
    obtain ⟨hf_pos, hproj_eq⟩ :=
      cd.proj_of_collinear h hp_cop hfp_pos hK_pos (hze_prop he).1 ha hb hcol_φ
    exact mem_filter.mpr
      ⟨(cd.mem_activePts_iff h hbez hd hB _).mpr ⟨hcop_φ, hf_pos, hproj_eq.symm ▸ hp⟩, hproj_eq⟩
  · intro e1 he1 e2 he2 hφ_eq
    obtain ⟨hcan1, a1, b1, ha1, hb1, hcol1⟩ := canOf_spec e1 he1
    obtain ⟨hcan2, a2, b2, ha2, hb2, hcol2⟩ := canOf_spec e2 he2
    have hsign_iff : (0 < e1.coord e1.nzSlot) ↔ (0 < e2.coord e2.nzSlot) := by
      have h1 : IsCanonical (φ e1 he1) ↔ (0 < e1.coord e1.nzSlot) := by
        dsimp only [φ]; split_ifs with hs1
        · exact ⟨fun _ => hs1, fun _ => hcan1⟩
        · exact ⟨fun hneg => (not_isCanonical_and_neg _ ⟨hcan1, hneg⟩).elim,
            fun hs => (hs1 hs).elim⟩
      have h2 : IsCanonical (φ e2 he2) ↔ (0 < e2.coord e2.nzSlot) := by
        dsimp only [φ]; split_ifs with hs2
        · exact ⟨fun _ => hs2, fun _ => hcan2⟩
        · exact ⟨fun hneg => (not_isCanonical_and_neg _ ⟨hcan2, hneg⟩).elim,
            fun hs => (hs2 hs).elim⟩
      rw [← h1, ← h2, hφ_eq]
    have hcan_eq : canOf e1 he1 = canOf e2 he2 := by
      dsimp only [φ] at hφ_eq
      by_cases hs1 : 0 < e1.coord e1.nzSlot
      · have hs2 : 0 < e2.coord e2.nzSlot := hsign_iff.mp hs1
        simp only [hs1, hs2, ↓reduceIte] at hφ_eq
        exact hφ_eq
      · have hs2 : ¬ (0 < e2.coord e2.nzSlot) := fun h2 => hs1 (hsign_iff.mpr h2)
        simp only [hs1, hs2, ↓reduceIte] at hφ_eq
        exact Prod.ext (neg_injective (congrArg Prod.fst hφ_eq))
          (neg_injective (congrArg Prod.snd hφ_eq))
    rw [← hcan_eq] at hcol2
    have hze_prop12 : (cd.g.mul3 e1 z_ref).smul (a1 * b2) =
        (cd.g.mul3 e2 z_ref).smul (a2 * b1) := by
      calc (cd.g.mul3 e1 z_ref).smul (a1 * b2)
        _ = ((cd.g.mul3 e1 z_ref).smul a1).smul b2 := by ext <;> (dsimp [Vec3.smul]; ring)
        _ = ((cd.zR (canOf e1 he1).1 (canOf e1 he1).2).smul b1).smul b2 := by rw [hcol1]
        _ = ((cd.zR (canOf e1 he1).1 (canOf e1 he1).2).smul b2).smul b1 := by
              ext <;> (dsimp [Vec3.smul]; ring)
        _ = ((cd.g.mul3 e2 z_ref).smul a2).smul b1 := by rw [← hcol2]
        _ = (cd.g.mul3 e2 z_ref).smul (a2 * b1) := by ext <;> (dsimp [Vec3.smul]; ring)
    let A1 : ℤ := a1 * b2
    let A2 : ℤ := a2 * b1
    have hA1 : A1 ≠ 0 := mul_ne_zero ha1 hb2
    have hA2 : A2 ≠ 0 := mul_ne_zero ha2 hb1
    have he_prop : e1.smul A1 = e2.smul A2 := by
      have hmul_adj := congrArg (fun v => cd.g.mul3 v (cd.g.adj3 z_ref)) hze_prop12
      have hsimp : ∀ (e : Vec3 ℤ) (A : ℤ),
          cd.g.mul3 ((cd.g.mul3 e z_ref).smul A) (cd.g.adj3 z_ref) =
            (e.smul A).smul (cd.g.norm3 z_ref) := fun e A => by
        rw [cd.g.mul3_smul_left, cd.g.mul3_assoc, cd.g.mul3_adj3,
          cd.g.mul3_comm e, cd.g.mul3_scalar]
        ext <;> (dsimp [Vec3.smul]; ring)
      rw [hsimp e1 A1, hsimp e2 A2] at hmul_adj
      exact Vec3.ext
        (mul_left_cancel₀ hz_norm (by simpa [Vec3.smul] using congrArg Vec3.x hmul_adj))
        (mul_left_cancel₀ hz_norm (by simpa [Vec3.smul] using congrArg Vec3.y hmul_adj))
        (mul_left_cancel₀ hz_norm (by simpa [Vec3.smul] using congrArg Vec3.z hmul_adj))
    have hA_sq : A1 ^ 2 = A2 ^ 2 := by
      have hsq12 : cd.g.mul3 (e1.smul A1) (e1.smul A1) = cd.g.mul3 (e2.smul A2) (e2.smul A2) := by
        rw [he_prop]
      rw [cd.g.mul3_smul_left, cd.g.mul3_smul_right, (cd.g.mem_mu2Finset h.hg).mp he1,
        cd.g.mul3_smul_left, cd.g.mul3_smul_right, (cd.g.mem_mu2Finset h.hg).mp he2] at hsq12
      have hx := congrArg Vec3.x hsq12
      dsimp only [Vec3.smul] at hx
      exact mul_right_cancel₀ (pow_ne_zero 2 h.hg) (by linear_combination hx)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hA_sq with hA_eq | hA_neg
    · rw [hA_eq] at he_prop
      exact Vec3.ext
        (mul_left_cancel₀ hA2 (by simpa [Vec3.smul] using congrArg Vec3.x he_prop))
        (mul_left_cancel₀ hA2 (by simpa [Vec3.smul] using congrArg Vec3.y he_prop))
        (mul_left_cancel₀ hA2 (by simpa [Vec3.smul] using congrArg Vec3.z he_prop))
    · exfalso
      rw [hA_neg] at he_prop
      have he2_eq : e2 = e1.smul (-1) := Vec3.ext
        (mul_left_cancel₀ hA2 (by
          have := congrArg Vec3.x he_prop; dsimp [Vec3.smul] at this ⊢; linear_combination -this))
        (mul_left_cancel₀ hA2 (by
          have := congrArg Vec3.y he_prop; dsimp [Vec3.smul] at this ⊢; linear_combination -this))
        (mul_left_cancel₀ hA2 (by
          have := congrArg Vec3.z he_prop; dsimp [Vec3.smul] at this ⊢; linear_combination -this))
      have he1_ne0 : e1 ≠ 0 := by
        intro hz0
        have := cd.g.ne_neg_of_mem_mu2Finset h.hg he1
        apply this; rw [hz0]; ext <;> simp [Vec3.smul]
      have hcoord_ne : e1.coord e1.nzSlot ≠ 0 := e1.coord_nzSlot_ne_zero he1_ne0
      rw [he2_eq, nzSlot_smul_neg_one, coord_smul_neg_one] at hsign_iff
      by_cases hpos : 0 < e1.coord e1.nzSlot
      · have := hsign_iff.mp hpos; omega
      · have hneg : 0 < -(e1.coord e1.nzSlot) := by omega
        exact hpos (hsign_iff.mpr hneg)
  · intro u hu_mem
    obtain ⟨hu_act, hproj_u⟩ := mem_filter.mp hu_mem
    obtain ⟨hcop_u, hf_u, _⟩ := (cd.mem_activePts_iff h hbez hd hB u).mp hu_act
    obtain ⟨hg0_pos, hnz_u, hvec_u⟩ := cd.hit_vec_eq h hf_u hproj_u
    let g0 := Int.gcd (cd.xOrigR u.1 u.2) (cd.yOrigR u.1 u.2)
    let z1 : Vec3 ℤ := (cd.zR u.1 u.2).smul cd.F'.c3
    have hz1_norm : cd.g.norm3 z1 ≠ 0 := by
      rw [cd.g.norm3_smul]; exact mul_ne_zero (pow_ne_zero 3 h.hc3.ne') hnz_u
    have hsq_prop : (cd.g.mul3 z1 z1).smul (C_ref : ℤ) = (cd.g.mul3 z_ref z_ref).smul (g0 : ℤ) := by
      have hα_eq : (cd.g.mul3 cd.α (cd.g.mul3 z1 z1)).smul (C_ref : ℤ) =
          (cd.g.mul3 cd.α (cd.g.mul3 z_ref z_ref)).smul (g0 : ℤ) := by
        have hz1_sq : cd.g.mul3 cd.α (cd.g.mul3 z1 z1) =
            (cd.g.mul3 cd.α (cd.g.mul3 (cd.zR u.1 u.2) (cd.zR u.1 u.2))).smul (cd.F'.c3 ^ 2) := by
          dsimp only [z1]
          simp only [cd.g.mul3_smul_left, cd.g.mul3_smul_right]
          ext <;> (dsimp [Vec3.smul]; ring)
        rw [hz1_sq, hvec_u, hmul_ref]
        ext <;> (dsimp [Vec3.smul]; ring)
      have hmul_adj := congrArg (fun v => cd.g.mul3 (cd.g.adj3 cd.α) v) hα_eq
      have hcancel : ∀ (w : Vec3 ℤ) (c : ℤ),
          cd.g.mul3 (cd.g.adj3 cd.α) ((cd.g.mul3 cd.α w).smul c) =
            (w.smul c).smul (cd.g.norm3 cd.α) := fun w c => by
        rw [cd.g.mul3_smul_right, ← cd.g.mul3_assoc, cd.g.mul3_comm (cd.g.adj3 cd.α) cd.α,
          cd.g.mul3_adj3, cd.g.mul3_scalar]
        ext <;> (dsimp [Vec3.smul]; ring)
      rw [hcancel (cd.g.mul3 z1 z1) (C_ref : ℤ),
        hcancel (cd.g.mul3 z_ref z_ref) (g0 : ℤ)] at hmul_adj
      exact Vec3.ext
        (mul_left_cancel₀ h.hα.ne' (by simpa [Vec3.smul] using congrArg Vec3.x hmul_adj))
        (mul_left_cancel₀ h.hα.ne' (by simpa [Vec3.smul] using congrArg Vec3.y hmul_adj))
        (mul_left_cancel₀ h.hα.ne' (by simpa [Vec3.smul] using congrArg Vec3.z hmul_adj))
    obtain ⟨e0, a0, b0, he0_mem, ha0, hb0, hcol0⟩ :=
      exists_mu2_collinear_of_sq_prop h.hg hC_pos hg0_pos hz1_norm hz_norm hsq_prop
    have hcol_u : (cd.g.mul3 e0 z_ref).smul a0 = (cd.zR u.1 u.2).smul (cd.F'.c3 * b0) := by
      rw [hcol0]; dsimp only [z1]; ext <;> (dsimp [Vec3.smul]; ring)
    have hcb0 : cd.F'.c3 * b0 ≠ 0 := mul_ne_zero h.hc3.ne' hb0
    obtain ⟨hcan_u, hcases_u⟩ := toCanonicalPair_spec hcop_u
    let c_u := toCanonicalPair u
    have hcol_cu : (cd.g.mul3 e0 z_ref).smul a0 = (cd.zR c_u.1 c_u.2).smul (cd.F'.c3 * b0) := by
      rcases hcases_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2]
      · rwa [h1, h2, cd.zR_neg]
    have hcan_e0 : canOf e0 he0_mem = c_u :=
      cd.canonical_param_unique h (canOf_spec e0 he0_mem).1 hcan_u
        (canOf_spec e0 he0_mem).2.choose_spec.choose_spec.1
        (canOf_spec e0 he0_mem).2.choose_spec.choose_spec.2.1
        ha0 hcb0 (canOf_spec e0 he0_mem).2.choose_spec.choose_spec.2.2 hcol_cu
    have he0_neg_mem : e0.smul (-1) ∈ cd.g.mu2Finset :=
      (cd.g.neg_mem_mu2Finset h.hg).mpr he0_mem
    have hcol_neg : (cd.g.mul3 (e0.smul (-1)) z_ref).smul (-a0) =
        (cd.zR c_u.1 c_u.2).smul (cd.F'.c3 * b0) := by
      rw [cd.g.mul3_smul_left, ← hcol_cu]
      ext <;> (dsimp [Vec3.smul]; ring)
    have hcan_neg : canOf (e0.smul (-1)) he0_neg_mem = c_u :=
      cd.canonical_param_unique h (canOf_spec (e0.smul (-1)) he0_neg_mem).1 hcan_u
        (canOf_spec (e0.smul (-1)) he0_neg_mem).2.choose_spec.choose_spec.1
        (canOf_spec (e0.smul (-1)) he0_neg_mem).2.choose_spec.choose_spec.2.1
        (neg_ne_zero.mpr ha0) hcb0
        (canOf_spec (e0.smul (-1)) he0_neg_mem).2.choose_spec.choose_spec.2.2 hcol_neg
    have he0_ne0 : e0 ≠ 0 := by
      intro hz0
      apply cd.g.ne_neg_of_mem_mu2Finset h.hg he0_mem
      rw [hz0]; ext <;> simp [Vec3.smul]
    have hcoord_ne : e0.coord e0.nzSlot ≠ 0 := e0.coord_nzSlot_ne_zero he0_ne0
    by_cases hu_can : IsCanonical u
    · have hcu_eq : c_u = u := by dsimp [c_u, toCanonicalPair]; simp only [hu_can, ↓reduceIte]
      by_cases hs0 : 0 < e0.coord e0.nzSlot
      · refine ⟨e0, he0_mem, ?_⟩
        dsimp only [φ]; simp only [hs0, ↓reduceIte, hcan_e0, hcu_eq]
      · refine ⟨e0.smul (-1), he0_neg_mem, ?_⟩
        have hs_neg : 0 < (e0.smul (-1)).coord (e0.smul (-1)).nzSlot := by
          rw [nzSlot_smul_neg_one, coord_smul_neg_one]; omega
        dsimp only [φ]; simp only [hs_neg, ↓reduceIte, hcan_neg, hcu_eq]
    · have hcu_eq : (-c_u.1, -c_u.2) = u := by
        dsimp [c_u, toCanonicalPair]; simp only [hu_can, ↓reduceIte, neg_neg, Prod.mk.eta]
      by_cases hs0 : 0 < e0.coord e0.nzSlot
      · refine ⟨e0.smul (-1), he0_neg_mem, ?_⟩
        have hs_neg : ¬ (0 < (e0.smul (-1)).coord (e0.smul (-1)).nzSlot) := by
          rw [nzSlot_smul_neg_one, coord_smul_neg_one]; omega
        dsimp only [φ]; simp only [hs_neg, ↓reduceIte, hcan_neg, hcu_eq]
      · refine ⟨e0, he0_mem, ?_⟩
        dsimp only [φ]; simp only [hs0, ↓reduceIte, hcan_e0, hcu_eq]

/-- Leading density contribution of a single quartic chart `cd` at residual index `d`. -/
def chartCoeff (cd : ChartData) (k_bez : ℕ) (hbez : cd.BezoutBound k_bez) (d : ℕ) : ℝ :=
  if Squarefree d then
    ∑ g0 ∈ cd.validDivisors d,
      (#(cd.admissibleClasses d g0) : ℝ) *
        (cd.regionOf k_bez hbez g0).coefficient (cd.period d g0)
  else 0

/-- Error-term coefficient of a single quartic chart `cd` at residual index `d`. -/
def chartErr (cd : ChartData) (k_bez : ℕ) (hbez : cd.BezoutBound k_bez) (d : ℕ) : ℝ :=
  if Squarefree d then
    ∑ g0 ∈ cd.validDivisors d,
      (#(cd.admissibleClasses d g0) : ℝ) * (cd.regionOf k_bez hbez g0).discrepancy
  else 0

lemma chartCoeff_nonneg (cd : ChartData) (k_bez : ℕ) (hbez : cd.BezoutBound k_bez) (d : ℕ) :
    0 ≤ cd.chartCoeff k_bez hbez d := by
  unfold chartCoeff
  split_ifs with hsqf
  · refine sum_nonneg fun g0 _ => mul_nonneg (Nat.cast_nonneg _) ?_
    unfold SphericalPoints.Region.coefficient
    exact mul_nonneg (Campana.density_pos _).le
      (div_nonneg (cd.regionOf k_bez hbez g0).area_nonneg (sq_nonneg _))
  · exact le_rfl

lemma chartCoeff_pos {cd : ChartData} {k_bez : ℕ} (hbez : cd.BezoutBound k_bez)
    {d g0 : ℕ} (hsqf : Squarefree d) (hg0 : g0 ∈ cd.validDivisors d)
    (hadm : (cd.admissibleClasses d g0).Nonempty) (hM : 0 < cd.period d g0)
    (harea : 0 < (cd.regionOf k_bez hbez g0).area) :
    0 < cd.chartCoeff k_bez hbez d := by
  unfold chartCoeff
  simp only [hsqf, ↓reduceIte]
  have hadm_pos : (0 : ℝ) < (#(cd.admissibleClasses d g0) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hadm)
  have hreg_pos : 0 < (cd.regionOf k_bez hbez g0).coefficient (cd.period d g0) := by
    unfold SphericalPoints.Region.coefficient
    exact mul_pos (Campana.density_pos _)
      (div_pos harea (sq_pos_of_pos (Nat.cast_pos.mpr hM)))
  refine Finset.sum_pos' (fun g1 _ => mul_nonneg (Nat.cast_nonneg _) ?_)
    ⟨g0, hg0, mul_pos hadm_pos hreg_pos⟩
  unfold SphericalPoints.Region.coefficient
  exact mul_nonneg (Campana.density_pos _).le
    (div_nonneg (cd.regionOf k_bez hbez g1).area_nonneg (sq_nonneg _))

lemma activePts_error {cd : ChartData} (h : cd.Valid) {k_bez : ℕ}
    (hbez : cd.BezoutBound k_bez) {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 1 ≤ B) :
    |(#(cd.activePts k_bez hbez d B) : ℝ) - cd.chartCoeff k_bez hbez d * Real.sqrt B| ≤
      cd.chartErr k_bez hbez d * B ^ (3 / 8 : ℝ) := by
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  let X : ℝ := B ^ (1 / 4 : ℝ)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hB_pos _
  have hX2 : X ^ 2 = Real.sqrt B := by
    dsimp [X]
    rw [← Real.rpow_mul_natCast hB_pos.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  have hX32 : X ^ (3 / 2 : ℝ) = B ^ (3 / 8 : ℝ) := by
    dsimp [X]
    rw [← Real.rpow_mul hB_pos.le]
    congr 1; norm_num
  rw [cd.card_activePts_eq_sum h hbez hd hB]
  unfold chartCoeff chartErr
  split_ifs with hsqf
  · rw [Nat.cast_sum, sum_mul, sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g0 hg0 => ?_)
    obtain ⟨hg0_pos, _⟩ := cd.le_resTot_of_mem_validDivisors h hg0
    let M := cd.period d g0
    have hM_pos : 0 < M := cd.period_pos h hd_pos hg0_pos
    have : NeZero M := ⟨hM_pos.ne'⟩
    let S := cd.regionOf k_bez hbez g0
    have hlhs : (#(cd.admissibleClasses d g0) : ℝ) * S.coefficient M * Real.sqrt B =
        ∑ _z ∈ cd.admissibleClasses d g0, S.coefficient M * X ^ 2 := by
      rw [← hX2, sum_const, nsmul_eq_mul, mul_assoc]
    have hrhs : (#(cd.admissibleClasses d g0) : ℝ) * S.discrepancy * B ^ (3 / 8 : ℝ) =
        ∑ _z ∈ cd.admissibleClasses d g0, S.discrepancy * X ^ (3 / 2 : ℝ) := by
      rw [← hX32, sum_const, nsmul_eq_mul, mul_assoc]
    change |((∑ z ∈ cd.admissibleClasses d g0, #(S.primitive z X) : ℕ) : ℝ) -
        (#(cd.admissibleClasses d g0) : ℝ) * S.coefficient M * Real.sqrt B| ≤
      (#(cd.admissibleClasses d g0) : ℝ) * S.discrepancy * B ^ (3 / 8 : ℝ)
    rw [Nat.cast_sum, hlhs, hrhs, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    have hz_cop : IsCoprime z.1 z.2 := ((cd.mem_admissibleClasses_iff h hd_pos hg0_pos z).mp hz).1
    exact S.primitive_error z hX_pos hz_cop
  · simp

lemma chartErr_le {cd : ChartData} (h : cd.Valid) {k_bez : ℕ}
    (hbez : cd.BezoutBound k_bez) {d : ℕ} (hd : 1 ≤ d) :
    cd.chartErr k_bez hbez d ≤
      (218880 * Campana.sieveCost + 1) * (cd.sizeNat : ℝ) ^ (27 * k_bez) * (d : ℝ) ^ 6 := by
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  let W : ℝ := (cd.sizeNat : ℝ)
  have hW1 : 1 ≤ W := Nat.one_le_cast.mpr (one_le_two.trans cd.two_le_sizeNat)
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hd1 : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hC0 : 0 ≤ 218880 * Campana.sieveCost + 1 := by
    have := Campana.sieveCost_nonneg; positivity
  unfold chartErr
  split_ifs with hsqf
  · have hcard_div : (#(cd.validDivisors d) : ℝ) ≤ 2 * W ^ (2 * k_bez) := by
      have hsub : cd.validDivisors d ⊆ Finset.range (cd.resTot + 1) := fun g0 hg0 =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (cd.le_resTot_of_mem_validDivisors h hg0).2)
      have hle1 : #(cd.validDivisors d) ≤ cd.resTot + 1 :=
        (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      have hpos : 1 ≤ cd.resTot := cd.resTot_pos h
      have hle2 : #(cd.validDivisors d) ≤ 2 * cd.resTot := by omega
      calc (#(cd.validDivisors d) : ℝ)
        _ ≤ ((2 * cd.resTot : ℕ) : ℝ) := Nat.cast_le.mpr hle2
        _ = 2 * (cd.resTot : ℝ) := by push_cast; ring
        _ ≤ 2 * W ^ (2 * k_bez) := mul_le_mul_of_nonneg_left hbez.1 (by norm_num)
    have hterm : ∀ g0 ∈ cd.validDivisors d,
        (#(cd.admissibleClasses d g0) : ℝ) * (cd.regionOf k_bez hbez g0).discrepancy ≤
          (109440 * Campana.sieveCost) * W ^ (25 * k_bez) * (d : ℝ) ^ 6 := fun g0 hg0 => by
      obtain ⟨hg0_pos, hg0_le⟩ := cd.le_resTot_of_mem_validDivisors h hg0
      let M := cd.period d g0
      have hM_pos : 0 < M := cd.period_pos h hd_pos hg0_pos
      have : NeZero M := ⟨hM_pos.ne'⟩
      have hadm_nat : #(cd.admissibleClasses d g0) ≤ M ^ 2 := by
        calc #(cd.admissibleClasses d g0)
          _ ≤ #(Finset.univ : Finset (ZMod M × ZMod M)) := Finset.card_le_univ _
          _ = M * M := by rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
          _ = M ^ 2 := (sq M).symm
      have hg0_W : (g0 : ℝ) ≤ W ^ (2 * k_bez) := (Nat.cast_le.mpr hg0_le).trans hbez.1
      have hM_W : (M : ℝ) ≤ W ^ (8 * k_bez) * (d : ℝ) ^ 3 := by
        have hMeq : (M : ℝ) = (cd.resTot : ℝ) * ((g0 : ℝ) * (d : ℝ)) ^ 3 := by
          dsimp [M]; rw [cd.period_eq]; push_cast; rfl
        rw [hMeq]
        have hgd : ((g0 : ℝ) * (d : ℝ)) ^ 3 ≤ (W ^ (2 * k_bez) * (d : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right hg0_W (Nat.cast_nonneg d)) 3
        calc (cd.resTot : ℝ) * ((g0 : ℝ) * (d : ℝ)) ^ 3
          _ ≤ W ^ (2 * k_bez) * (W ^ (2 * k_bez) * (d : ℝ)) ^ 3 :=
                mul_le_mul hbez.1 hgd (by positivity) (by positivity)
          _ = W ^ (8 * k_bez) * (d : ℝ) ^ 3 := by
                rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add,
                  show 2 * k_bez + 2 * k_bez * 3 = 8 * k_bez by omega]
      have hadm_W : (#(cd.admissibleClasses d g0) : ℝ) ≤ W ^ (16 * k_bez) * (d : ℝ) ^ 6 := by
        calc (#(cd.admissibleClasses d g0) : ℝ)
          _ ≤ ((M ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hadm_nat
          _ = (M : ℝ) ^ 2 := by push_cast; rfl
          _ ≤ (W ^ (8 * k_bez) * (d : ℝ) ^ 3) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg M) hM_W 2
          _ = W ^ (16 * k_bez) * (d : ℝ) ^ 6 := by
                rw [mul_pow, ← pow_mul, ← pow_mul,
                  show 8 * k_bez * 2 = 16 * k_bez by omega]
      have hdisc_eq : (cd.regionOf k_bez hbez g0).discrepancy =
          (109440 * Campana.sieveCost) * W ^ (9 * k_bez) := by
        rw [cd.regionOf_eq hbez hg0_le]
        let S0 := cd.chartRegion (cd.rDom k_bez) (cd.one_le_rDom k_bez) g0
          (cd.inside_rDom hbez hg0_le)
        have hcost : S0.cost = 57 := by
          unfold SphericalPoints.Region.cost
          change 2 * (28 : ℝ) + 1 = 57; norm_num
        have hR : S0.R ^ (3 / 2 : ℝ) = 512 * W ^ (9 * k_bez) := by
          change (cd.rDom k_bez) ^ (3 / 2 : ℝ) = _
          have hrDom : cd.rDom k_bez = (cd.rNat k_bez : ℝ) ^ (2 : ℕ) := by
            unfold rDom; push_cast; rfl
          rw [hrDom, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          unfold rNat
          push_cast
          rw [mul_pow, ← pow_mul, show 3 * k_bez * 3 = 9 * k_bez by omega]
          ring
        change 15 / 4 * S0.cost * Campana.sieveCost * S0.R ^ (3 / 2 : ℝ) = _
        rw [hcost, hR]; ring
      rw [hdisc_eq]
      have hsc : 0 ≤ (109440 * Campana.sieveCost) * W ^ (9 * k_bez) := by
        have := Campana.sieveCost_nonneg; positivity
      calc (#(cd.admissibleClasses d g0) : ℝ) * ((109440 * Campana.sieveCost) * W ^ (9 * k_bez))
        _ ≤ (W ^ (16 * k_bez) * (d : ℝ) ^ 6) * ((109440 * Campana.sieveCost) * W ^ (9 * k_bez)) :=
              mul_le_mul_of_nonneg_right hadm_W hsc
        _ = (109440 * Campana.sieveCost) * (W ^ (16 * k_bez) * W ^ (9 * k_bez)) * (d : ℝ) ^ 6 := by
              ring
        _ = (109440 * Campana.sieveCost) * W ^ (25 * k_bez) * (d : ℝ) ^ 6 := by
              rw [← pow_add, show 16 * k_bez + 9 * k_bez = 25 * k_bez by omega]
    have hsum := Finset.sum_le_card_nsmul (cd.validDivisors d) _ _ hterm
    rw [nsmul_eq_mul] at hsum
    have hterm_nn : 0 ≤ (109440 * Campana.sieveCost) * W ^ (25 * k_bez) * (d : ℝ) ^ 6 := by
      have := Campana.sieveCost_nonneg; positivity
    calc ∑ g0 ∈ cd.validDivisors d,
          (#(cd.admissibleClasses d g0) : ℝ) * (cd.regionOf k_bez hbez g0).discrepancy
      _ ≤ (#(cd.validDivisors d) : ℝ) *
            ((109440 * Campana.sieveCost) * W ^ (25 * k_bez) * (d : ℝ) ^ 6) := hsum
      _ ≤ (2 * W ^ (2 * k_bez)) *
            ((109440 * Campana.sieveCost) * W ^ (25 * k_bez) * (d : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_right hcard_div hterm_nn
      _ = (218880 * Campana.sieveCost) * (W ^ (2 * k_bez) * W ^ (25 * k_bez)) * (d : ℝ) ^ 6 := by
            ring
      _ = (218880 * Campana.sieveCost) * W ^ (27 * k_bez) * (d : ℝ) ^ 6 := by
            rw [← pow_add, show 2 * k_bez + 25 * k_bez = 27 * k_bez by omega]
      _ ≤ (218880 * Campana.sieveCost + 1) * W ^ (27 * k_bez) * (d : ℝ) ^ 6 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hW0 _)) (by positivity)
  · positivity

attribute [irreducible] activePts chartCoeff chartErr

end ChartData

/-! ## Global fixed-`d` stratum asymptotic and exact non-emptiness criterion -/

private lemma card_vec3Box_le {N : ℕ} (hN : 1 ≤ N) :
    #(CubicSpec.vec3Box N) ≤ 27 * N ^ 3 := by
  let I := Icc (-(N : ℤ)) (N : ℤ)
  have hI : #I = 2 * N + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
  have himg : #(CubicSpec.vec3Box N) ≤ #((I ×ˢ I) ×ˢ I) := Finset.card_image_le
  rw [Finset.card_product, Finset.card_product, hI] at himg
  have h3 : 2 * N + 1 ≤ 3 * N := by omega
  calc #(CubicSpec.vec3Box N)
    _ ≤ (2 * N + 1) * (2 * N + 1) * (2 * N + 1) := himg
    _ ≤ (3 * N) * (3 * N) * (3 * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul h3 h3) h3
    _ = 27 * N ^ 3 := by ring

private lemma card_eq_sum_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) :
    #s = ∑ b ∈ t, #(s.filter fun a => f a = b) := by
  have h1 : s = t.biUnion (fun b => s.filter fun a => f a = b) := by
    ext a
    rw [Finset.mem_biUnion]
    simp only [mem_filter]
    exact ⟨fun ha => ⟨f a, hf a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
  conv_lhs => rw [h1]
  refine Finset.card_biUnion fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
  exact hne ((mem_filter.mp ha1).2.symm.trans (mem_filter.mp ha2).2)

/-- Fixed-residual stratum asymptotic and exact non-emptiness criterion:
For any separable integer binary cubic form `F`, there exist an error exponent `K_str : ℕ`,
a constant `C_str > 0`, and a stratum density function `coeff : ℕ → ℝ` (`0 ≤ coeff d`) such that
for all `d ≥ 1`:
1. `∀ B ≥ 1`, `|(#(stratum F B d) : ℝ) - coeff d * Real.sqrt B| ≤ C_str * (d : ℝ) ^ K_str * B ^ (3 / 8 : ℝ)`.
2. `0 < coeff d ↔ ∃ B0 : ℝ, 1 ≤ B0 ∧ (stratum F B0 d).Nonempty`. -/
theorem stratum_asymptotic {F : BinaryCubic} (hF : F.Separable) :
    ∃ (K_str : ℕ) (C_str : ℝ) (coeff : ℕ → ℝ),
      0 < C_str ∧
      (∀ d, 0 ≤ coeff d) ∧
      (∀ {d : ℕ} {B : ℝ}, 1 ≤ d → 1 ≤ B →
        |(#(stratum F B d) : ℝ) - coeff d * Real.sqrt B| ≤
          C_str * (d : ℝ) ^ K_str * B ^ (3 / 8 : ℝ)) ∧
      (∀ {d : ℕ}, 1 ≤ d →
        (0 < coeff d ↔ ∃ B0 : ℝ, 1 ≤ B0 ∧ (stratum F B0 d).Nonempty)) := by
  obtain ⟨A, hc3⟩ := F.exists_pos_c3 hF
  have hF' : (F.transform A).Separable := F.separable_transform hF A
  have hg : (F.transform A).cubicSpec.discr ≠ 0 := CubicSpec.cubicSpec_discr_ne hF' hc3
  have hmu_pos : 0 < #((F.transform A).cubicSpec.mu2Finset) :=
    (F.transform A).cubicSpec.card_mu2Finset_pos hg
  have hmu_rpos : (0 : ℝ) < (#((F.transform A).cubicSpec.mu2Finset) : ℝ) :=
    Nat.cast_pos.mpr hmu_pos
  have hmu_ge1 : (1 : ℝ) ≤ (#((F.transform A).cubicSpec.mu2Finset) : ℝ) :=
    Nat.one_le_cast.mpr hmu_pos
  obtain ⟨C_mult, hCm1, hDesc⟩ := (F.transform A).exists_bounded_multiplier hF' hc3
  obtain ⟨k_bez, hk1, hBez_all⟩ := exists_uniform_chart_bezout F A
  let B_iso (d : ℕ) : ℕ := 21 * (F.transform A).cubicSpec.conicScale * (C_mult * d)
  let hasSmallIso (d : ℕ) (α : Vec3 ℤ) : Prop :=
    ∃ p0 ∈ CubicSpec.vec3Box (B_iso d), p0 ≠ 0 ∧ ((F.transform A).cubicSpec.conicMat α).quad p0 = 0
  obtain ⟨p0Of, hp0Of_spec⟩ : ∃ p0Of : ℕ → Vec3 ℤ → Vec3 ℤ,
      ∀ (d : ℕ) (α : Vec3 ℤ), hasSmallIso d α →
        p0Of d α ∈ CubicSpec.vec3Box (B_iso d) ∧ p0Of d α ≠ 0 ∧
          ((F.transform A).cubicSpec.conicMat α).quad (p0Of d α) = 0 := by
    refine ⟨fun d α => if h : hasSmallIso d α then h.choose else 0, fun d α h => ?_⟩
    simp only [h, ↓reduceDIte]
    exact h.choose_spec
  obtain ⟨reps, hreps_valid, hreps_neq, hreps_ex, hreps_card_le⟩ :
      ∃ reps : ℕ → Finset (Vec3 ℤ),
        (∀ (d : ℕ) {α : Vec3 ℤ}, α ∈ reps d →
          (⟨F, A, α, p0Of d α⟩ : ChartData).Valid ∧
            α.maxAbs ≤ C_mult * d ∧ (p0Of d α).maxAbs ≤ B_iso d) ∧
        (∀ (d : ℕ) {α1 α2 : Vec3 ℤ}, α1 ∈ reps d → α2 ∈ reps d → α1 ≠ α2 →
          ¬ (F.transform A).cubicSpec.ProjSqEquiv α1 α2) ∧
        (∀ (d : ℕ) {α0 : Vec3 ℤ},
          α0.maxAbs ≤ C_mult * d → 0 < (F.transform A).cubicSpec.norm3 α0 →
            hasSmallIso d α0 →
            ∃ α_p ∈ reps d, (F.transform A).cubicSpec.ProjSqEquiv α0 α_p) ∧
        (∀ {d : ℕ}, 1 ≤ d → #(reps d) ≤ 27 * (C_mult * d) ^ 3) := by
    let g := (F.transform A).cubicSpec
    let candBox (d : ℕ) : Finset (Vec3 ℤ) :=
      (CubicSpec.vec3Box (C_mult * d)).filter fun α => 0 < g.norm3 α ∧ hasSmallIso d α
    let reps0 (d : ℕ) : Finset (Vec3 ℤ) :=
      (dedupList g.ProjSqEquiv (candBox d).toList).toFinset
    have hsub : ∀ d, reps0 d ⊆ candBox d := fun d α hα =>
      Finset.mem_toList.mp (dedupList_sub g.ProjSqEquiv (List.mem_toFinset.mp hα))
    refine ⟨reps0, ?_, ?_, ?_, ?_⟩
    · intro d α hα
      obtain ⟨hbox, hnorm, hiso⟩ := mem_filter.mp (hsub d hα)
      obtain ⟨hp0_box, hp0_ne, hp0_q⟩ := hp0Of_spec d α hiso
      exact ⟨⟨hF, hc3, hnorm, hp0_ne, hp0_q⟩,
        CubicSpec.mem_vec3Box.mp hbox, CubicSpec.mem_vec3Box.mp hp0_box⟩
    · intro d α1 α2 h1 h2 hne
      exact pairwise_symm_ne (fun hnot hr => hnot (g.projSqEquiv_symm hr))
        (dedupList_pairwise g.ProjSqEquiv (candBox d).toList)
        (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2) hne
    · intro d α0 hmax hnorm hiso
      have hcand : α0 ∈ candBox d :=
        mem_filter.mpr ⟨CubicSpec.mem_vec3Box.mpr hmax, hnorm, hiso⟩
      obtain ⟨α_p, hmem, heq⟩ := dedupList_exists_equiv g.ProjSqEquiv g.projSqEquiv_refl
        (Finset.mem_toList.mpr hcand)
      exact ⟨α_p, List.mem_toFinset.mpr hmem, heq⟩
    · intro d hd
      have hsub2 : candBox d ⊆ CubicSpec.vec3Box (C_mult * d) := filter_subset _ _
      exact ((Finset.card_le_card (hsub d)).trans (Finset.card_le_card hsub2)).trans
        (card_vec3Box_le (Nat.mul_le_mul hCm1 hd))
  obtain ⟨chartActive, hact_eq⟩ :
      ∃ chartActive : ℕ → ℝ → Vec3 ℤ → Finset (ℤ × ℤ),
        ∀ (d : ℕ) (B : ℝ) (α : Vec3 ℤ) (hv : (⟨F, A, α, p0Of d α⟩ : ChartData).Valid),
          chartActive d B α =
            (⟨F, A, α, p0Of d α⟩ : ChartData).activePts k_bez (hBez_all α (p0Of d α) hv) d B := by
    refine ⟨fun d B α => if hv : (⟨F, A, α, p0Of d α⟩ : ChartData).Valid then
      (⟨F, A, α, p0Of d α⟩ : ChartData).activePts k_bez (hBez_all α (p0Of d α) hv) d B else ∅,
      fun d B α hv => ?_⟩
    simp only [hv, ↓reduceDIte]
  obtain ⟨chartMain, hmain_nn, hmain_eq⟩ :
      ∃ chartMain : ℕ → Vec3 ℤ → ℝ,
        (∀ d α, 0 ≤ chartMain d α) ∧
        ∀ (d : ℕ) (α : Vec3 ℤ) (hv : (⟨F, A, α, p0Of d α⟩ : ChartData).Valid),
          chartMain d α =
            (⟨F, A, α, p0Of d α⟩ : ChartData).chartCoeff k_bez (hBez_all α (p0Of d α) hv) d := by
    refine ⟨fun d α => if hv : (⟨F, A, α, p0Of d α⟩ : ChartData).Valid then
      (⟨F, A, α, p0Of d α⟩ : ChartData).chartCoeff k_bez (hBez_all α (p0Of d α) hv) d else 0,
      fun d α => ?_, fun d α hv => ?_⟩
    · dsimp only; split_ifs with hv
      · exact (⟨F, A, α, p0Of d α⟩ : ChartData).chartCoeff_nonneg k_bez (hBez_all α (p0Of d α) hv) d
      · exact le_rfl
    · simp only [hv, ↓reduceDIte]
  obtain ⟨chartRem, hrem_eq⟩ :
      ∃ chartRem : ℕ → Vec3 ℤ → ℝ,
        ∀ (d : ℕ) (α : Vec3 ℤ) (hv : (⟨F, A, α, p0Of d α⟩ : ChartData).Valid),
          chartRem d α =
            (⟨F, A, α, p0Of d α⟩ : ChartData).chartErr k_bez (hBez_all α (p0Of d α) hv) d := by
    refine ⟨fun d α => if hv : (⟨F, A, α, p0Of d α⟩ : ChartData).Valid then
      (⟨F, A, α, p0Of d α⟩ : ChartData).chartErr k_bez (hBez_all α (p0Of d α) hv) d else 0,
      fun d α hv => ?_⟩
    simp only [hv, ↓reduceDIte]
  obtain ⟨coeff, hcoeff_nn, hcoeff_eq⟩ :
      ∃ coeff : ℕ → ℝ,
        (∀ d, 0 ≤ coeff d) ∧
        ∀ {d : ℕ}, 1 ≤ d →
          coeff d =
            (∑ α ∈ reps d, chartMain d α) / (#((F.transform A).cubicSpec.mu2Finset) : ℝ) := by
    refine ⟨fun d => if 1 ≤ d then
      (∑ α ∈ reps d, chartMain d α) / (#((F.transform A).cubicSpec.mu2Finset) : ℝ) else 0,
      fun d => ?_, fun {d} hd => ?_⟩
    · dsimp only; split_ifs with hd
      · exact div_nonneg (sum_nonneg fun α _ => hmain_nn d α) hmu_rpos.le
      · exact le_rfl
    · simp only [hd, ↓reduceIte]
  have hfiber_sum : ∀ {d : ℕ} {B : ℝ}, 1 ≤ d → 1 ≤ B →
      #(stratum F B d) * #((F.transform A).cubicSpec.mu2Finset) =
        ∑ α ∈ reps d, #(chartActive d B α) :=
    fun {d B} hd hB => by
    have hcard_each : ∀ α ∈ reps d,
        #(chartActive d B α) =
          ∑ p ∈ stratum F B d,
            #((chartActive d B α).filter fun u =>
              (⟨F, A, α, p0Of d α⟩ : ChartData).projPoint u.1 u.2 = p) :=
      fun α hα => by
        have hv := (hreps_valid d hα).1
        refine card_eq_sum_fiber (chartActive d B α) (stratum F B d)
          (fun u => (⟨F, A, α, p0Of d α⟩ : ChartData).projPoint u.1 u.2) fun u hu => ?_
        rw [hact_eq d B α hv] at hu
        exact (((⟨F, A, α, p0Of d α⟩ : ChartData).mem_activePts_iff hv
          (hBez_all α (p0Of d α) hv) hd hB u).mp hu).2.2
    rw [Finset.sum_congr rfl hcard_each, Finset.sum_comm]
    have hinner : ∀ p ∈ stratum F B d,
        (∑ α ∈ reps d,
          #((chartActive d B α).filter fun u =>
            (⟨F, A, α, p0Of d α⟩ : ChartData).projPoint u.1 u.2 = p)) =
        #((F.transform A).cubicSpec.mu2Finset) := fun p hp => by
      obtain ⟨hp_posC, hp_res⟩ := mem_filter.mp hp
      obtain ⟨hp_cop, _, hfp_pos, hfp_full⟩ := mem_positiveSquareful.mp hp_posC
      let q := A.inv.act p
      let γ_p : Vec3 ℤ := ⟨(F.transform A).c3 * q.1, -q.2, 0⟩
      have hq_cop : IsCoprime q.1 q.2 := by
        obtain ⟨u, v, huv⟩ := hp_cop
        rw [← A.act_inv p] at huv
        dsimp [SL2Z.act] at huv
        refine ⟨u * A.a + v * A.c, u * A.b + v * A.d, ?_⟩
        dsimp [q, SL2Z.act]
        linear_combination huv
      have hfq_eq : (F.transform A).eval q = F.eval p := by
        dsimp [q]; rw [F.eval_transform A (A.inv.act p), A.act_inv p]
      obtain ⟨α0, z0, k0, hα0_pos, hα0_max, hk0_ne, hα0_eq⟩ :=
        hDesc hq_cop (hfq_eq ▸ hfp_pos) (hfq_eq ▸ hfp_full) (hfq_eq ▸ hp_res)
      have hγ_norm_pos : 0 < (F.transform A).cubicSpec.norm3 γ_p := by
        dsimp [γ_p]; rw [CubicSpec.norm3_linear, hfq_eq]
        exact mul_pos (sq_pos_of_pos hc3) hfp_pos
      have hz0_norm : (F.transform A).cubicSpec.norm3 z0 ≠ 0 := by
        intro hz0
        have hn := congrArg (F.transform A).cubicSpec.norm3 hα0_eq
        rw [CubicSpec.norm3_smul, CubicSpec.norm3_mul3, CubicSpec.norm3_mul3,
          hz0, mul_zero, mul_zero] at hn
        exact mul_ne_zero (pow_ne_zero 3 (pow_ne_zero 2 hk0_ne)) hγ_norm_pos.ne' hn
      have hz0_ne : z0 ≠ 0 := by
        intro hz0; apply hz0_norm; rw [hz0]; simp [CubicSpec.norm3]
      have hz0_q : ((F.transform A).cubicSpec.conicMat α0).quad z0 = 0 := by
        rw [CubicSpec.quad_conicMat, ← hα0_eq]; dsimp [Vec3.smul]; ring
      have hdet0 : ((F.transform A).cubicSpec.conicMat α0).det ≠ 0 := by
        rw [CubicSpec.det_conicMat]; exact neg_ne_zero.mpr hα0_pos.ne'
      obtain ⟨p0_w, hp0_ne, _, hp0_q, hp0_max⟩ :=
        ((F.transform A).cubicSpec.conicMat α0).exists_small_isotropic hdet0 ⟨z0, hz0_ne, hz0_q⟩
      have hp0_le : p0_w.maxAbs ≤ B_iso d := by
        calc p0_w.maxAbs
          _ ≤ 21 * ((F.transform A).cubicSpec.conicMat α0).matL1 := hp0_max
          _ ≤ 21 * ((F.transform A).cubicSpec.conicScale * α0.maxAbs) :=
                Nat.mul_le_mul_left 21 ((F.transform A).cubicSpec.matL1_conicMat_le α0)
          _ ≤ 21 * ((F.transform A).cubicSpec.conicScale * (C_mult * d)) :=
                Nat.mul_le_mul_left 21 (Nat.mul_le_mul_left _ hα0_max)
          _ = B_iso d := by dsimp [B_iso]; ring
      obtain ⟨α_p, hαp_reps, hα0_αp⟩ :=
        hreps_ex d hα0_max hα0_pos ⟨p0_w, CubicSpec.mem_vec3Box.mpr hp0_le, hp0_ne, hp0_q⟩
      have hα0_γ : (F.transform A).cubicSpec.ProjSqEquiv α0 γ_p :=
        (F.transform A).cubicSpec.projSqEquiv_of_sqEquiv ⟨z0, k0, hk0_ne, hz0_norm, hα0_eq⟩
      have hαp_γ : (F.transform A).cubicSpec.ProjSqEquiv α_p γ_p :=
        (F.transform A).cubicSpec.projSqEquiv_trans
          ((F.transform A).cubicSpec.projSqEquiv_symm hα0_αp) hα0_γ
      rw [Finset.sum_eq_single α_p]
      · have hv := (hreps_valid d hαp_reps).1
        rw [hact_eq d B α_p hv]
        exact (⟨F, A, α_p, p0Of d α_p⟩ : ChartData).card_fiber_eq_mu2 hv
          (hBez_all α_p (p0Of d α_p) hv) hd hB hp hαp_γ
      · intro α hα hne
        have hv := (hreps_valid d hα).1
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu hproj_u
        rw [hact_eq d B α hv] at hu
        obtain ⟨_, hf_u, _⟩ :=
          ((⟨F, A, α, p0Of d α⟩ : ChartData).mem_activePts_iff hv
            (hBez_all α (p0Of d α) hv) hd hB u).mp hu
        have hα_γ : (F.transform A).cubicSpec.ProjSqEquiv α γ_p :=
          (⟨F, A, α, p0Of d α⟩ : ChartData).hit_projSqEquiv hv hf_u hproj_u
        exact hreps_neq d hα hαp_reps hne
          ((F.transform A).cubicSpec.projSqEquiv_of_common hγ_norm_pos.ne' hα_γ hαp_γ)
      · intro hnot; exact (hnot hαp_reps).elim
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  let C_W : ℕ := 2 + C_mult + 21 * (F.transform A).cubicSpec.conicScale * C_mult
  have hCW_pos : 1 ≤ C_W := by dsimp [C_W]; omega
  let C_chart : ℝ := 218880 * Campana.sieveCost + 1
  have hCchart_pos : 0 < C_chart := by have := Campana.sieveCost_nonneg; dsimp [C_chart]; positivity
  let K_str : ℕ := 27 * k_bez + 9
  let C_str : ℝ := 27 * (C_mult : ℝ) ^ 3 * C_chart * (C_W : ℝ) ^ (27 * k_bez)
  have hCstr_pos : 0 < C_str := by
    have : (1 : ℝ) ≤ C_mult := Nat.one_le_cast.mpr hCm1
    have : (1 : ℝ) ≤ C_W := Nat.one_le_cast.mpr hCW_pos
    dsimp [C_str]; positivity
  have hasymp : ∀ {d : ℕ} {B : ℝ}, 1 ≤ d → 1 ≤ B →
      |(#(stratum F B d) : ℝ) - coeff d * Real.sqrt B| ≤
        C_str * (d : ℝ) ^ K_str * B ^ (3 / 8 : ℝ) := fun {d B} hd hB => by
    have hB_pos : 0 < B := zero_lt_one.trans_le hB
    have hsum_active :
        (#(stratum F B d) : ℝ) * (#((F.transform A).cubicSpec.mu2Finset) : ℝ) =
          ∑ α ∈ reps d, (#(chartActive d B α) : ℝ) := by
      have hnat := hfiber_sum hd hB
      exact_mod_cast hnat
    have hcoeff_d :
        coeff d * (#((F.transform A).cubicSpec.mu2Finset) : ℝ) =
          ∑ α ∈ reps d, chartMain d α := by
      rw [hcoeff_eq hd]
      exact div_mul_cancel₀ _ hmu_rpos.ne'
    have hdiff_mul :
        ((#(stratum F B d) : ℝ) - coeff d * Real.sqrt B) *
            (#((F.transform A).cubicSpec.mu2Finset) : ℝ) =
          ∑ α ∈ reps d, ((#(chartActive d B α) : ℝ) - chartMain d α * Real.sqrt B) := by
      calc ((#(stratum F B d) : ℝ) - coeff d * Real.sqrt B) *
              (#((F.transform A).cubicSpec.mu2Finset) : ℝ)
        _ = (#(stratum F B d) : ℝ) * (#((F.transform A).cubicSpec.mu2Finset) : ℝ) -
              (coeff d * (#((F.transform A).cubicSpec.mu2Finset) : ℝ)) * Real.sqrt B := by ring
        _ = (∑ α ∈ reps d, (#(chartActive d B α) : ℝ)) -
              (∑ α ∈ reps d, chartMain d α) * Real.sqrt B := by rw [hsum_active, hcoeff_d]
        _ = ∑ α ∈ reps d, ((#(chartActive d B α) : ℝ) - chartMain d α * Real.sqrt B) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hsum_err :
        |∑ α ∈ reps d, ((#(chartActive d B α) : ℝ) - chartMain d α * Real.sqrt B)| ≤
          (∑ α ∈ reps d, chartRem d α) * B ^ (3 / 8 : ℝ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => ?_)
      have hv := (hreps_valid d hα).1
      rw [hact_eq d B α hv, hmain_eq d α hv, hrem_eq d α hv]
      exact (⟨F, A, α, p0Of d α⟩ : ChartData).activePts_error hv (hBez_all α (p0Of d α) hv) hd hB
    have hrem_each : ∀ α ∈ reps d,
        chartRem d α ≤ C_chart * ((C_W : ℝ) ^ (27 * k_bez) * (d : ℝ) ^ (27 * k_bez + 6)) :=
      fun α hα => by
        obtain ⟨hv, hα_max, hp0_max⟩ := hreps_valid d hα
        rw [hrem_eq d α hv]
        have hsize_le : (⟨F, A, α, p0Of d α⟩ : ChartData).sizeNat ≤ C_W * d := by
          dsimp [ChartData.sizeNat, C_W, B_iso] at hp0_max ⊢
          nlinarith
        have hW_le : ((⟨F, A, α, p0Of d α⟩ : ChartData).sizeNat : ℝ) ≤ (C_W : ℝ) * (d : ℝ) :=
          by exact_mod_cast hsize_le
        calc (⟨F, A, α, p0Of d α⟩ : ChartData).chartErr k_bez (hBez_all α (p0Of d α) hv) d
          _ ≤ C_chart * ((⟨F, A, α, p0Of d α⟩ : ChartData).sizeNat : ℝ) ^ (27 * k_bez) *
                (d : ℝ) ^ 6 :=
                (⟨F, A, α, p0Of d α⟩ : ChartData).chartErr_le hv (hBez_all α (p0Of d α) hv) hd
          _ ≤ C_chart * ((C_W : ℝ) * (d : ℝ)) ^ (27 * k_bez) * (d : ℝ) ^ 6 := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le _) hCchart_pos.le)
                  (by positivity)
          _ = C_chart * ((C_W : ℝ) ^ (27 * k_bez) * (d : ℝ) ^ (27 * k_bez + 6)) := by
                rw [mul_pow, mul_assoc, mul_assoc, ← pow_add]
    have hreps_card : (#(reps d) : ℝ) ≤ 27 * (C_mult : ℝ) ^ 3 * (d : ℝ) ^ 3 := by
      calc (#(reps d) : ℝ)
        _ ≤ ((27 * (C_mult * d) ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr (hreps_card_le hd)
        _ = 27 * (C_mult : ℝ) ^ 3 * (d : ℝ) ^ 3 := by push_cast; ring
    have hrem_sum : ∑ α ∈ reps d, chartRem d α ≤ C_str * (d : ℝ) ^ K_str := by
      have h1 := Finset.sum_le_card_nsmul (reps d) _ _ hrem_each
      rw [nsmul_eq_mul] at h1
      calc ∑ α ∈ reps d, chartRem d α
        _ ≤ (#(reps d) : ℝ) *
              (C_chart * ((C_W : ℝ) ^ (27 * k_bez) * (d : ℝ) ^ (27 * k_bez + 6))) := h1
        _ ≤ (27 * (C_mult : ℝ) ^ 3 * (d : ℝ) ^ 3) *
              (C_chart * ((C_W : ℝ) ^ (27 * k_bez) * (d : ℝ) ^ (27 * k_bez + 6))) :=
              mul_le_mul_of_nonneg_right hreps_card (by positivity)
        _ = C_str * ((d : ℝ) ^ 3 * (d : ℝ) ^ (27 * k_bez + 6)) := by dsimp [C_str]; ring
        _ = C_str * (d : ℝ) ^ K_str := by
              rw [← pow_add, show 3 + (27 * k_bez + 6) = K_str by dsimp [K_str]; omega]
    have htot_err :
        |((#(stratum F B d) : ℝ) - coeff d * Real.sqrt B) *
            (#((F.transform A).cubicSpec.mu2Finset) : ℝ)| ≤
          C_str * (d : ℝ) ^ K_str * B ^ (3 / 8 : ℝ) := by
      rw [hdiff_mul]
      exact hsum_err.trans
        (mul_le_mul_of_nonneg_right hrem_sum (Real.rpow_nonneg hB_pos.le _))
    rw [abs_mul, abs_of_pos hmu_rpos] at htot_err
    have hle_mul :
        |(#(stratum F B d) : ℝ) - coeff d * Real.sqrt B| * 1 ≤
          |(#(stratum F B d) : ℝ) - coeff d * Real.sqrt B| *
            (#((F.transform A).cubicSpec.mu2Finset) : ℝ) :=
      mul_le_mul_of_nonneg_left hmu_ge1 (abs_nonneg _)
    rw [mul_one] at hle_mul
    exact hle_mul.trans htot_err
  refine ⟨K_str, C_str, coeff, hCstr_pos, hcoeff_nn, hasymp, fun {d} hd => ⟨?_, ?_⟩⟩
  · intro hpos
    let E_d : ℝ := C_str * (d : ℝ) ^ K_str
    have hEd_nn : 0 ≤ E_d := by dsimp [E_d]; positivity
    let T0 : ℝ := max 1 ((E_d + 1) / coeff d)
    have hT0_ge1 : 1 ≤ T0 := le_max_left _ _
    have hT0_pos : 0 < T0 := zero_lt_one.trans_le hT0_ge1
    have hT0_div : (E_d + 1) / coeff d ≤ T0 := le_max_right _ _
    have hcoeff_T0 : E_d + 1 ≤ T0 * coeff d := (div_le_iff₀ hpos).mp hT0_div
    let B0 : ℝ := T0 ^ 8
    have hB0_ge1 : 1 ≤ B0 := one_le_pow₀ hT0_ge1
    have hsqrt_B0 : Real.sqrt B0 = T0 ^ 4 := by
      have hsq : B0 = (T0 ^ 4) ^ 2 := by dsimp [B0]; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hrpow_B0 : B0 ^ (3 / 8 : ℝ) = T0 ^ 3 := by
      dsimp [B0]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0_pos.le,
        show ((8 : ℕ) : ℝ) * (3 / 8 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have herr0 := hasymp hd hB0_ge1
    change |(#(stratum F B0 d) : ℝ) - coeff d * Real.sqrt B0| ≤ E_d * B0 ^ (3 / 8 : ℝ) at herr0
    rw [hsqrt_B0, hrpow_B0] at herr0
    have hlow : coeff d * T0 ^ 4 - (#(stratum F B0 d) : ℝ) ≤ E_d * T0 ^ 3 :=
      (le_abs_self _).trans ((abs_sub_comm _ _).le.trans herr0)
    have hT3_ge1 : 1 ≤ T0 ^ 3 := one_le_pow₀ hT0_ge1
    have hmain_ge : E_d * T0 ^ 3 + 1 ≤ coeff d * T0 ^ 4 := by
      calc E_d * T0 ^ 3 + 1
        _ ≤ E_d * T0 ^ 3 + T0 ^ 3 := by linarith
        _ = (E_d + 1) * T0 ^ 3 := by ring
        _ ≤ (T0 * coeff d) * T0 ^ 3 :=
              mul_le_mul_of_nonneg_right hcoeff_T0 (by positivity)
        _ = coeff d * T0 ^ 4 := by ring
    have hcard_ge1 : (1 : ℝ) ≤ (#(stratum F B0 d) : ℝ) := by linarith
    have hcard_pos : 0 < #(stratum F B0 d) := by
      exact_mod_cast (zero_lt_one.trans_le hcard_ge1)
    exact ⟨B0, hB0_ge1, Finset.card_pos.mp hcard_pos⟩
  · rintro ⟨B0, hB0, hne_str⟩
    have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
    have hB0_pos : 0 < B0 := zero_lt_one.trans_le hB0
    have hprod_pos : 0 < #(stratum F B0 d) * #((F.transform A).cubicSpec.mu2Finset) :=
      mul_pos (Finset.card_pos.mpr hne_str) hmu_pos
    rw [hfiber_sum hd hB0] at hprod_pos
    obtain ⟨α0, hα0_reps, hact_pos⟩ : ∃ α0 ∈ reps d, 0 < #(chartActive d B0 α0) := by
      by_contra! hall
      have h0 : ∑ α ∈ reps d, #(chartActive d B0 α) = 0 :=
        Finset.sum_eq_zero fun α hα => Nat.eq_zero_of_le_zero (hall α hα)
      omega
    have hv0 := (hreps_valid d hα0_reps).1
    rw [hact_eq d B0 α0 hv0] at hact_pos
    let cd0 : ChartData := ⟨F, A, α0, p0Of d α0⟩
    let hbez0 := hBez_all α0 (p0Of d α0) hv0
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hact_pos
    have hsqf : Squarefree d := by
      by_contra hns
      rw [cd0.activePts_of_not_squarefree hbez0 hns B0] at hu0
      exact Finset.notMem_empty u0 hu0
    rw [cd0.activePts_of_squarefree hbez0 hsqf B0] at hu0
    rw [Finset.mem_biUnion] at hu0
    obtain ⟨g0, hg0_mem, hu0_1⟩ := hu0
    rw [Finset.mem_biUnion] at hu0_1
    obtain ⟨z0, hz0_mem, hprim0⟩ := hu0_1
    obtain ⟨hg0_pos, hg0_le⟩ := cd0.le_resTot_of_mem_validDivisors hv0 hg0_mem
    obtain ⟨_, _, hf0_pos, hx0_le, hy0_le⟩ :=
      (cd0.mem_primitive_regionOf_iff hbez0 hg0_le z0 hB0_pos u0).mp hprim0
    have harea_pos : 0 < (cd0.regionOf k_bez hbez0 g0).area := by
      rw [cd0.regionOf_eq hbez0 hg0_le]
      exact cd0.chartRegion_area_pos (cd0.rDom k_bez) (cd0.one_le_rDom k_bez) hg0_pos
        (cd0.inside_rDom hbez0 hg0_le) hB0_pos hf0_pos hx0_le hy0_le
    have hM0_pos : 0 < cd0.period d g0 := cd0.period_pos hv0 hd_pos hg0_pos
    have hmain0_pos : 0 < chartMain d α0 := by
      rw [hmain_eq d α0 hv0]
      exact cd0.chartCoeff_pos hbez0 hsqf hg0_mem ⟨z0, hz0_mem⟩ hM0_pos harea_pos
    have hsum_main_pos : 0 < ∑ α ∈ reps d, chartMain d α :=
      Finset.sum_pos' (fun α _ => hmain_nn d α) ⟨α0, hα0_reps, hmain0_pos⟩
    rw [hcoeff_eq hd]
    exact div_pos hsum_main_pos hmu_rpos

end BinaryCubicCampana
