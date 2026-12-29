module

public import TruthMines.Results.BinaryCubicCampana.QuadDescent

/-!
# Cubic square-class descent: `(1 + 2)` idempotent glue and `3D` Minkowski

Using `QuadDescent` (`natSqfree`, `minkowski_linear_forms`, `signedSqfree`, and
`QuadSpec.exists_bounded_multiplier`), proves bounded integral square-class descent
`BinaryCubic.exists_bounded_multiplier` (`α.maxAbs ≤ C_mult * d`, `0 < F.cubicSpec.norm3 α`)
for every separable binary cubic form `F` with `0 < F.c3`.
-/

@[expose] public section

open Finset Matrix MeasureTheory Polynomial
open TruthMines.Core.NumberTheory
open scoped Classical

noncomputable section

namespace BinaryCubicCampana

/-! ## Cubic square-class descent: `(1 + 2)` idempotent glue and `3D` Minkowski -/

namespace CubicSpec

private def vecAdd (u v : Vec3 ℤ) : Vec3 ℤ :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

private lemma maxAbs_vecAdd_le (u v : Vec3 ℤ) :
    (vecAdd u v).maxAbs ≤ u.maxAbs + v.maxAbs := by
  unfold vecAdd Vec3.maxAbs
  have hx : (u.x + v.x).natAbs ≤ u.maxAbs + v.maxAbs :=
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  have hy : (u.y + v.y).natAbs ≤ u.maxAbs + v.maxAbs :=
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hz : (u.z + v.z).natAbs ≤ u.maxAbs + v.maxAbs :=
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)))
  exact max_le hx (max_le hy hz)

private lemma maxAbs_smul (u : Vec3 ℤ) (c : ℤ) :
    (u.smul c).maxAbs = c.natAbs * u.maxAbs := by
  unfold Vec3.smul Vec3.maxAbs
  simp only [Int.natAbs_mul, Nat.mul_max_mul_left]

lemma norm3_ne_zero_of_no_int_root {g : CubicSpec} (hirr : ∀ r : ℤ, g.evalPoly r ≠ 0)
    {w : Vec3 ℤ} (hw : w ≠ 0) : g.norm3 w ≠ 0 := by
  have hrat_ne : ∀ q : ℚ,
      q ^ 3 + (g.a2 : ℚ) * q ^ 2 + (g.a1 : ℚ) * q + (g.a0 : ℚ) ≠ 0 := fun q hq => by
    have hqC : (q : ℂ) ^ 3 + (g.a2 : ℂ) * (q : ℂ) ^ 2 + (g.a1 : ℂ) * (q : ℂ) + (g.a0 : ℂ) = 0 := by
      exact_mod_cast hq
    obtain ⟨r, hr⟩ := rat_isInteger_of_isIntegral (g.isIntegral_root_of_cubic hqC)
    rw [← hr] at hq
    have hrZ : g.evalPoly r = 0 := by
      have hQ : ((g.evalPoly r : ℤ) : ℚ) = 0 := by
        dsimp [evalPoly]; push_cast; simpa using hq
      exact Int.cast_eq_zero.mp hQ
    exact hirr r hrZ
  have hlin_ne : ∀ L0 L1 : ℤ, (L0 ≠ 0 ∨ L1 ≠ 0) → g.norm3 ⟨L0, L1, 0⟩ ≠ 0 :=
    fun L0 L1 hne hn0 => by
      by_cases hL1 : L1 = 0
      · have hL0 : L0 = 0 := by simpa [norm3, hL1] using hn0
        exact hne.elim (fun h => h hL0) (fun h => h hL1)
      · let q : ℚ := -(L0 : ℚ) / (L1 : ℚ)
        have hL1Q : (L1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hL1
        apply hrat_ne q
        have hnQ : (L0 : ℚ) ^ 3 - (g.a2 : ℚ) * (L0 : ℚ) ^ 2 * (L1 : ℚ) +
            (g.a1 : ℚ) * (L0 : ℚ) * (L1 : ℚ) ^ 2 - (g.a0 : ℚ) * (L1 : ℚ) ^ 3 = 0 := by
          have : ((g.norm3 ⟨L0, L1, 0⟩ : ℤ) : ℚ) = 0 := by rw [hn0, Int.cast_zero]
          dsimp [norm3] at this; push_cast at this; linarith
        dsimp [q]; field_simp [hL1Q]; linarith
  intro hn0
  by_cases hwz : w.z = 0
  · have hxy : w.x ≠ 0 ∨ w.y ≠ 0 := by
      by_contra h0; push Not at h0
      exact hw (Vec3.ext h0.1 h0.2 hwz)
    have hw_eq : w = ⟨w.x, w.y, 0⟩ := Vec3.ext rfl rfl hwz
    rw [hw_eq] at hn0
    exact hlin_ne w.x w.y hxy hn0
  · let u : Vec3 ℤ := ⟨w.z * g.a2 - w.y, w.z, 0⟩
    let L0 : ℤ := (w.z * g.a2 - w.y) * w.x - w.z ^ 2 * g.a0
    let L1 : ℤ := (w.z * g.a2 - w.y) * w.y + w.z * w.x - w.z ^ 2 * g.a1
    have hmul_eq : g.mul3 u w = ⟨L0, L1, 0⟩ := by
      ext <;> dsimp [u, L0, L1, mul3] <;> ring
    have hnorm_L : g.norm3 ⟨L0, L1, 0⟩ = 0 := by
      rw [← hmul_eq, g.norm3_mul3, hn0, mul_zero]
    have hL01 : L0 = 0 ∧ L1 = 0 := by
      by_contra hne
      have hor : L0 ≠ 0 ∨ L1 ≠ 0 := by
        by_cases h0 : L0 = 0
        · exact Or.inr fun h1 => hne ⟨h0, h1⟩
        · exact Or.inl h0
      exact hlin_ne L0 L1 hor hnorm_L
    let q : ℚ := ((w.y - w.z * g.a2 : ℤ) : ℚ) / (w.z : ℚ)
    have hwzQ : (w.z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hwz
    apply hrat_ne q
    have hid : (w.z : ℚ) ^ 2 * (q ^ 3 + (g.a2 : ℚ) * q ^ 2 + (g.a1 : ℚ) * q + (g.a0 : ℚ)) +
        ((L0 : ℚ) + (L1 : ℚ) * q) =
        (((w.z * g.a2 - w.y : ℤ) : ℚ) + (w.z : ℚ) * q) *
          ((w.x : ℚ) + (w.y : ℚ) * q + (w.z : ℚ) * q ^ 2) := by
      dsimp [L0, L1]; push_cast; ring
    have hrhs0 : (((w.z * g.a2 - w.y : ℤ) : ℚ) + (w.z : ℚ) * q) = 0 := by
      dsimp [q]; field_simp [hwzQ]; push_cast; ring
    rw [hL01.1, hL01.2, hrhs0, zero_mul, Int.cast_zero, zero_mul, add_zero, add_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 hwzQ)

private lemma exists_bounded_multiplier_reducible {g : CubicSpec} (hg : g.discr ≠ 0)
    (r1 : ℤ) (hr1 : g.evalPoly r1 = 0) :
    ∃ C_g : ℕ, 1 ≤ C_g ∧ ∀ {x y : ℤ} {D_star u1 : ℕ},
      IsCoprime x y → 0 < D_star → 0 < u1 →
        g.norm3 ⟨x, -y, 0⟩ = (D_star : ℤ) * (u1 : ℤ) ^ 2 →
          ∃ (α z : Vec3 ℤ) (k : ℤ),
            0 < g.norm3 α ∧ α.maxAbs ≤ C_g * D_star ∧ k ≠ 0 ∧
            (⟨x, -y, 0⟩ : Vec3 ℤ).smul (k ^ 2) = g.mul3 α (g.mul3 z z) := by
  let h : QuadSpec := ⟨g.a2 + r1, r1 ^ 2 + g.a2 * r1 + g.a1⟩
  have ha2 : g.a2 = h.b1 - r1 := by dsimp [h]; ring
  have ha1 : g.a1 = h.b0 - r1 * h.b1 := by dsimp [h]; ring
  have ha0 : g.a0 = -r1 * h.b0 := by
    dsimp [evalPoly] at hr1; dsimp [h]; linarith
  let Δg : ℤ := h.eval2 r1
  have hdisc_fac : g.discr = Δg ^ 2 * h.discr2 := by
    dsimp [discr, Δg, QuadSpec.eval2, QuadSpec.discr2]
    rw [ha2, ha1, ha0]; ring
  have hΔg_ne : Δg ≠ 0 := fun h0 =>
    hg (by rw [hdisc_fac, h0, zero_pow (by decide), zero_mul])
  have hsep_h : h.discr2 ≠ 0 := right_ne_zero_of_mul (hdisc_fac ▸ hg)
  obtain ⟨C_h, hCh1, hQuad⟩ := h.exists_bounded_multiplier hsep_h
  let E_lin : Vec3 ℤ := ⟨h.b0, h.b1, 1⟩
  let E_quad : Vec3 ℤ := ⟨r1 * (r1 + h.b1), -h.b1, -1⟩
  let M_eq : ℕ := (g.mul3 ⟨1, 0, 0⟩ E_quad).maxAbs + (g.mul3 ⟨0, 1, 0⟩ E_quad).maxAbs
  let C_g : ℕ := 1 + Δg.natAbs ^ 3 * (E_lin.maxAbs + M_eq * C_h)
  refine ⟨C_g, by dsimp [C_g]; omega, ?_⟩
  intro x y D_star u1 hcop hD hu1 hnorm_eq
  let L_val : ℤ := x - r1 * y
  let H_val : ℤ := h.norm2 (x, -y)
  have hfac : g.norm3 ⟨x, -y, 0⟩ = L_val * H_val := by
    dsimp [norm3, L_val, H_val, QuadSpec.norm2]
    rw [ha2, ha1, ha0]; ring
  have hprod_pos : 0 < L_val * H_val := by
    rw [← hfac, hnorm_eq]; positivity
  have hL_ne : L_val ≠ 0 := left_ne_zero_of_mul hprod_pos.ne'
  have hH_ne : H_val ≠ 0 := right_ne_zero_of_mul hprod_pos.ne'
  have hnat_prod : L_val.natAbs * H_val.natAbs = D_star * u1 ^ 2 := by
    have habs : (g.norm3 ⟨x, -y, 0⟩).natAbs = D_star * u1 ^ 2 := by
      have : ((D_star * u1 ^ 2 : ℕ) : ℤ) = g.norm3 ⟨x, -y, 0⟩ := by
        rw [hnorm_eq]; push_cast; rfl
      exact_mod_cast (congrArg Int.natAbs this).symm
    rw [← Int.natAbs_mul, ← hfac, habs]
  have hgcd_le : Nat.gcd L_val.natAbs H_val.natAbs ≤ Δg.natAbs := by
    let gLH : ℕ := Int.gcd L_val H_val
    have hg1 : (gLH : ℤ) ∣ L_val := Int.gcd_dvd_left L_val H_val
    have hg2 : (gLH : ℤ) ∣ H_val := Int.gcd_dvd_right L_val H_val
    have hdy2 : (gLH : ℤ) ∣ Δg * y ^ 2 := by
      have hid : Δg * y ^ 2 = H_val - (x + (r1 + h.b1) * y) * L_val := by
        dsimp [Δg, H_val, L_val, QuadSpec.eval2, QuadSpec.norm2]; ring
      rw [hid]; exact dvd_sub hg2 (dvd_mul_of_dvd_right hg1 _)
    have hdx2 : (gLH : ℤ) ∣ Δg * x ^ 2 := by
      have hid : Δg * x ^ 2 = r1 ^ 2 * (Δg * y ^ 2) + Δg * (x + r1 * y) * L_val := by
        dsimp [L_val]; ring
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hdy2 _) (dvd_mul_of_dvd_right hg1 _)
    obtain ⟨a, b, hab⟩ := (hcop.pow_left (m := 2)).pow_right (n := 2)
    have hd_Δ : (gLH : ℤ) ∣ Δg := by
      have hid : Δg = a * (Δg * x ^ 2) + b * (Δg * y ^ 2) := by linear_combination -Δg * hab
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hdx2 _) (dvd_mul_of_dvd_right hdy2 _)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hΔg_ne) (Int.natAbs_dvd_natAbs.mpr hd_Δ)
  obtain ⟨hDL_le, hDH_le⟩ :=
    natSqfree_factor_bound (Int.natAbs_pos.mpr hL_ne) (Int.natAbs_pos.mpr hH_ne) hD hu1 hnat_prod
  have hDL_bound : natSqfree L_val.natAbs ≤ D_star * Δg.natAbs ^ 2 :=
    hDL_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgcd_le 2))
  have hDH_bound : natSqfree H_val.natAbs ≤ D_star * Δg.natAbs ^ 2 :=
    hDH_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgcd_le 2))
  let α_L : ℤ := signedSqfree L_val
  let u_L : ℕ := natSqroot L_val.natAbs
  have hL_eq : α_L * (u_L : ℤ) ^ 2 = L_val := signedSqfree_mul_sq hL_ne
  let D_H : ℕ := natSqfree H_val.natAbs
  let u_H : ℕ := natSqroot H_val.natAbs
  have hH_decomp : H_val.natAbs = D_H * u_H ^ 2 :=
    (natSqfree_mul_sq (Int.natAbs_pos.mpr hH_ne)).symm
  obtain ⟨β, z_H, k_H, hkH_ne, hHβ_pos, hβ_max, hβ_eq⟩ :=
    hQuad hcop (natSqfree_pos _) (natSqroot_pos _) hH_decomp
  let α : Vec3 ℤ :=
    vecAdd (E_lin.smul (Δg * α_L)) ((g.mul3 ⟨β.1, β.2, 0⟩ E_quad).smul Δg)
  let z : Vec3 ℤ :=
    vecAdd (E_lin.smul ((u_L : ℤ) * k_H)) (g.mul3 ⟨z_H.1, z_H.2, 0⟩ E_quad)
  let k : ℤ := Δg ^ 2 * k_H
  refine ⟨α, z, k, ?_, ?_, mul_ne_zero (pow_ne_zero 2 hΔg_ne) hkH_ne, ?_⟩
  · have hnorm_α : g.norm3 α = Δg ^ 6 * (α_L * h.norm2 β) := by
      dsimp [α, vecAdd, E_lin, E_quad, Vec3.smul, mul3, norm3, Δg,
        QuadSpec.eval2, QuadSpec.norm2]
      rw [ha2, ha1, ha0]; ring
    rw [hnorm_α]
    have hLα_pos : 0 < L_val * α_L := mul_signedSqfree_pos hL_ne
    have hprod4 : 0 < (L_val * H_val) * (α_L * h.norm2 β) := by
      have : (L_val * H_val) * (α_L * h.norm2 β) = (L_val * α_L) * (H_val * h.norm2 β) := by ring
      rw [this]; exact mul_pos hLα_pos hHβ_pos
    have hαβ_pos : 0 < α_L * h.norm2 β := pos_of_mul_pos_right hprod4 hprod_pos.le
    have hΔ6_pos : 0 < Δg ^ 6 := by
      have : Δg ^ 6 = (Δg ^ 3) ^ 2 := by ring
      rw [this]; exact sq_pos_of_ne_zero (pow_ne_zero 3 hΔg_ne)
    exact mul_pos hΔ6_pos hαβ_pos
  · have h1 := maxAbs_vecAdd_le (E_lin.smul (Δg * α_L)) ((g.mul3 ⟨β.1, β.2, 0⟩ E_quad).smul Δg)
    rw [maxAbs_smul, maxAbs_smul, Int.natAbs_mul] at h1
    have hαL_le : α_L.natAbs ≤ D_star * Δg.natAbs ^ 2 := by
      rw [natAbs_signedSqfree]; exact hDL_bound
    have hβ_split : g.mul3 ⟨β.1, β.2, 0⟩ E_quad =
        vecAdd ((g.mul3 ⟨1, 0, 0⟩ E_quad).smul β.1) ((g.mul3 ⟨0, 1, 0⟩ E_quad).smul β.2) := by
      ext <;> (dsimp [vecAdd, Vec3.smul, mul3]; ring)
    have hβ_quad_le : (g.mul3 ⟨β.1, β.2, 0⟩ E_quad).maxAbs ≤ M_eq * (C_h * D_H) := by
      rw [hβ_split]
      calc (vecAdd ((g.mul3 ⟨1, 0, 0⟩ E_quad).smul β.1)
              ((g.mul3 ⟨0, 1, 0⟩ E_quad).smul β.2)).maxAbs
        _ ≤ ((g.mul3 ⟨1, 0, 0⟩ E_quad).smul β.1).maxAbs +
              ((g.mul3 ⟨0, 1, 0⟩ E_quad).smul β.2).maxAbs := maxAbs_vecAdd_le _ _
        _ = β.1.natAbs * (g.mul3 ⟨1, 0, 0⟩ E_quad).maxAbs +
              β.2.natAbs * (g.mul3 ⟨0, 1, 0⟩ E_quad).maxAbs := by rw [maxAbs_smul, maxAbs_smul]
        _ ≤ (C_h * D_H) * (g.mul3 ⟨1, 0, 0⟩ E_quad).maxAbs +
              (C_h * D_H) * (g.mul3 ⟨0, 1, 0⟩ E_quad).maxAbs :=
            Nat.add_le_add
              (Nat.mul_le_mul_right _ ((le_max_left _ _).trans hβ_max))
              (Nat.mul_le_mul_right _ ((le_max_right _ _).trans hβ_max))
        _ = M_eq * (C_h * D_H) := by dsimp [M_eq]; ring
    calc α.maxAbs
      _ ≤ Δg.natAbs * α_L.natAbs * E_lin.maxAbs +
            Δg.natAbs * (g.mul3 ⟨β.1, β.2, 0⟩ E_quad).maxAbs := h1
      _ ≤ Δg.natAbs * (D_star * Δg.natAbs ^ 2) * E_lin.maxAbs +
            Δg.natAbs * (M_eq * (C_h * (D_star * Δg.natAbs ^ 2))) :=
          Nat.add_le_add
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hαL_le))
            (Nat.mul_le_mul_left _ (hβ_quad_le.trans
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDH_bound))))
      _ = (Δg.natAbs ^ 3 * (E_lin.maxAbs + M_eq * C_h)) * D_star := by ring
      _ ≤ C_g * D_star := Nat.mul_le_mul_right _ (by dsimp [C_g]; omega)
  · have hglue : g.mul3 α (g.mul3 z z) =
        vecAdd (E_lin.smul (Δg ^ 3 * k_H ^ 2 * (α_L * (u_L : ℤ) ^ 2)))
          ((g.mul3 ⟨(h.mul2 β (h.mul2 z_H z_H)).1, (h.mul2 β (h.mul2 z_H z_H)).2, 0⟩ E_quad).smul
            (Δg ^ 3)) := by
      refine Vec3.ext ?_ ?_ ?_ <;>
        { dsimp [α, z, vecAdd, Vec3.smul, E_lin, E_quad, Δg, mul3, QuadSpec.mul2, QuadSpec.eval2]
          rw [ha2, ha1, ha0]; ring }
    have hβ1 : (h.mul2 β (h.mul2 z_H z_H)).1 = k_H ^ 2 * x := (congrArg Prod.fst hβ_eq).symm
    have hβ2 : (h.mul2 β (h.mul2 z_H z_H)).2 = k_H ^ 2 * (-y) := (congrArg Prod.snd hβ_eq).symm
    rw [hglue, hL_eq, hβ1, hβ2]
    refine Vec3.ext ?_ ?_ ?_ <;>
      { dsimp [k, L_val, vecAdd, Vec3.smul, E_lin, E_quad, Δg, mul3, QuadSpec.eval2]
        simp only [ha2, ha1, ha0]; ring }

private lemma cubic_sublattice_dvd (g : CubicSpec) (u1 : ℕ) (x y r0 c0 c1 c2 : ℤ)
    (hA : ((u1 : ℤ) ^ 2) ∣ (x - y * r0)) (hB : ((u1 : ℤ) ^ 2) ∣ g.evalPoly r0) :
    let w : Vec3 ℤ := ⟨(u1 : ℤ) * c0 - r0 * c1, c1 - r0 * c2, c2⟩
    (((u1 : ℤ) ^ 2) ∣ (g.mul3 ⟨x, -y, 0⟩ (g.mul3 (g.adj3 w) (g.adj3 w))).x) ∧
    (((u1 : ℤ) ^ 2) ∣ (g.mul3 ⟨x, -y, 0⟩ (g.mul3 (g.adj3 w) (g.adj3 w))).y) ∧
    (((u1 : ℤ) ^ 2) ∣ (g.mul3 ⟨x, -y, 0⟩ (g.mul3 (g.adj3 w) (g.adj3 w))).z) := by
  intro w
  have hx_2 : (x : ZMod (u1 ^ 2)) = (y : ZMod (u1 ^ 2)) * (r0 : ZMod (u1 ^ 2)) := by
    have hz : (((x - y * r0) : ℤ) : ZMod (u1 ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hA)
    push_cast at hz; linear_combination hz
  have ha0_2 : (g.a0 : ZMod (u1 ^ 2)) =
      -(r0 : ZMod (u1 ^ 2)) ^ 3 - (g.a2 : ZMod (u1 ^ 2)) * (r0 : ZMod (u1 ^ 2)) ^ 2 -
        (g.a1 : ZMod (u1 ^ 2)) * (r0 : ZMod (u1 ^ 2)) := by
    have hz : ((g.evalPoly r0 : ℤ) : ZMod (u1 ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hB)
    dsimp [evalPoly] at hz; push_cast at hz; linear_combination hz
  have hu1_2 : (u1 : ZMod (u1 ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self (u1 ^ 2)
  have hu1_3 : (u1 : ZMod (u1 ^ 2)) ^ 3 = 0 := by
    rw [show (u1 : ZMod (u1 ^ 2)) ^ 3 = (u1 : ZMod (u1 ^ 2)) ^ 2 * (u1 : ZMod (u1 ^ 2)) by ring,
      hu1_2, zero_mul]
  have hu1_4 : (u1 : ZMod (u1 ^ 2)) ^ 4 = 0 := by
    rw [show (u1 : ZMod (u1 ^ 2)) ^ 4 = ((u1 : ZMod (u1 ^ 2)) ^ 2) ^ 2 by ring,
      hu1_2, zero_pow (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [w, mul3, adj3]; push_cast; rw [hx_2, ha0_2]
    ring_nf; simp only [hu1_2, hu1_3, hu1_4]; ring
  · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [w, mul3, adj3]; push_cast; rw [hx_2, ha0_2]
    ring_nf; simp only [hu1_2, hu1_3, hu1_4]; ring
  · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [w, mul3, adj3]; push_cast; rw [hx_2, ha0_2]
    ring_nf; simp only [hu1_2, hu1_3]; ring

private lemma cubic_minkowski_step {g : CubicSpec} (hg : g.discr ≠ 0) (cr : CubicRoots g)
    (x y r0 : ℤ) (D_star u1 : ℕ) (hD : 0 < D_star) (hu1 : 0 < u1)
    (hnorm_eq : g.norm3 ⟨x, -y, 0⟩ = (D_star : ℤ) * (u1 : ℤ) ^ 2) :
    let S3 : ℝ := 1 + Real.sqrt |(g.discr : ℝ)|
    ∃ c0 c1 c2 : ℤ,
      (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ∧
      ‖eval3Z ⟨(u1 : ℤ) * c0 - r0 * c1, c1 - r0 * c2, c2⟩ cr.t1‖ ^ 2 ≤
        2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖ ∧
      ‖eval3Z ⟨(u1 : ℤ) * c0 - r0 * c1, c1 - r0 * c2, c2⟩ cr.t2‖ ^ 2 ≤
        2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖ ∧
      ‖eval3Z ⟨(u1 : ℤ) * c0 - r0 * c1, c1 - r0 * c2, c2⟩ cr.t3‖ ^ 2 ≤
        2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖ := by
  intro S3
  let sd3 : ℝ := Real.sqrt |(g.discr : ℝ)|
  have hdisc_pos : 0 < |(g.discr : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hg)
  have hsd3_pos : 0 < sd3 := Real.sqrt_pos.mpr hdisc_pos
  have hsd3_sq : sd3 ^ 2 = |(g.discr : ℝ)| := Real.sq_sqrt hdisc_pos.le
  have hS3_ge1 : 1 ≤ S3 := by change 1 ≤ 1 + sd3; linarith
  have hS3_cube : sd3 < S3 ^ 3 := by
    change sd3 < (1 + sd3) ^ 3; nlinarith [hsd3_pos]
  let B3 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(u1 : ℝ), -(r0 : ℝ), 0], ![0, 1, -(r0 : ℝ)], ![0, 0, 1]]
  have hdet_B3 : B3.det = (u1 : ℝ) := by
    simp [B3, Matrix.det_fin_three]
  have hprod_norms :
      ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖ * ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖ * ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖ =
        (D_star : ℝ) * (u1 : ℝ) ^ 2 := by
    have hC : g.norm3 ((⟨x, -y, 0⟩ : Vec3 ℤ).map (Int.castRingHom ℂ)) =
        eval3Z ⟨x, -y, 0⟩ cr.t1 * eval3Z ⟨x, -y, 0⟩ cr.t2 * eval3Z ⟨x, -y, 0⟩ cr.t3 :=
      cr.norm3_eq_prod _
    have hmap : ((g.norm3 ⟨x, -y, 0⟩ : ℤ) : ℂ) =
        g.norm3 ((⟨x, -y, 0⟩ : Vec3 ℤ).map (Int.castRingHom ℂ)) :=
      g.map_norm3 (Int.castRingHom ℂ) ⟨x, -y, 0⟩
    have hn := congrArg norm (hmap.trans hC)
    rw [norm_mul, norm_mul, hnorm_eq] at hn
    have hl : ‖(((D_star : ℤ) * (u1 : ℤ) ^ 2 : ℤ) : ℂ)‖ = (D_star : ℝ) * (u1 : ℝ) ^ 2 := by
      push_cast
      rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    linarith
  have hγ_pos : 0 < ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖ ∧
      0 < ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖ ∧ 0 < ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖ := by
    have hrhs : 0 < (D_star : ℝ) * (u1 : ℝ) ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · by_contra hle
      have h0 : ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, zero_mul, zero_mul] at hprod_norms; linarith
    · by_contra hle
      have h0 : ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, mul_zero, zero_mul] at hprod_norms; linarith
    · by_contra hle
      have h0 : ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, mul_zero] at hprod_norms; linarith
  rcases cr.shape with ⟨r1, r2, r3, ht1, ht2, ht3⟩ | ⟨r1, a, b, hb_pos, ht1, ht2, ht3⟩
  · let V3 : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, r1, r1 ^ 2], ![1, r2, r2 ^ 2], ![1, r3, r3 ^ 2]]
    have hdet_V3 : V3.det = (r2 - r1) * (r3 - r1) * (r3 - r2) := by
      simp [V3, Matrix.det_fin_three]; ring
    have hvand_r : V3.det ^ 2 = (g.discr : ℝ) := by
      have hC := cr.vandermonde_sq
      rw [ht1, ht2, ht3] at hC
      have hR : (((r1 - r2) * (r1 - r3) * (r2 - r3)) ^ 2 : ℝ) = (g.discr : ℝ) := by
        exact_mod_cast hC
      rw [hdet_V3]; linear_combination hR
    have habs_V3 : |V3.det| = sd3 := by
      have h1 : |V3.det| ^ 2 = sd3 ^ 2 := by
        rw [sq_abs, hvand_r, hsd3_sq, abs_of_nonneg (by linarith [sq_nonneg V3.det])]
      exact (sq_eq_sq₀ (abs_nonneg _) hsd3_pos.le).mp h1
    let A3 : Matrix (Fin 3) (Fin 3) ℝ := V3 * B3
    have hdet_A3 : |A3.det| = sd3 * (u1 : ℝ) := by
      rw [Matrix.det_mul, abs_mul, habs_V3, hdet_B3, abs_of_nonneg (Nat.cast_nonneg _)]
    have hdet_ne : A3.det ≠ 0 := abs_pos.mp (by rw [hdet_A3]; positivity)
    let γ1 := ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖
    let γ2 := ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖
    let γ3 := ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖
    let r_vec : Fin 3 → ℝ := ![S3 * Real.sqrt γ1, S3 * Real.sqrt γ2, S3 * Real.sqrt γ3]
    have hr_pos : ∀ i, 0 < r_vec i := fun i => by
      fin_cases i <;> [have := hγ_pos.1; have := hγ_pos.2.1; have := hγ_pos.2.2] <;>
        (dsimp [r_vec]; positivity)
    have hvol : |A3.det| < ∏ i : Fin 3, r_vec i := by
      rw [Fin.prod_univ_three, hdet_A3]
      dsimp [r_vec]
      have hsqrt_prod : Real.sqrt γ1 * Real.sqrt γ2 * Real.sqrt γ3 =
          Real.sqrt (D_star : ℝ) * (u1 : ℝ) := by
        rw [← Real.sqrt_mul hγ_pos.1.le, ← Real.sqrt_mul (mul_nonneg hγ_pos.1.le hγ_pos.2.1.le),
          hprod_norms, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
      have hD1 : (1 : ℝ) ≤ Real.sqrt (D_star : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast hD)
      calc sd3 * (u1 : ℝ)
        _ < S3 ^ 3 * (u1 : ℝ) := mul_lt_mul_of_pos_right hS3_cube (Nat.cast_pos.mpr hu1)
        _ ≤ S3 ^ 3 * (Real.sqrt (D_star : ℝ) * (u1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _) hD1) (by positivity)
        _ = (S3 * Real.sqrt γ1) * (S3 * Real.sqrt γ2) * (S3 * Real.sqrt γ3) := by
            rw [← hsqrt_prod]; ring
    obtain ⟨c, hc_ne, hc_box⟩ := minkowski_linear_forms A3 r_vec hdet_ne hr_pos hvol
    have hc_or : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hc_ne (funext fun i => by fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2])
    refine ⟨c 0, c 1, c 2, hc_or, ?_, ?_, ?_⟩
    · let w : Vec3 ℤ := ⟨(u1 : ℤ) * c 0 - r0 * c 1, c 1 - r0 * c 2, c 2⟩
      have hb0 := hc_box 0; dsimp [r_vec] at hb0
      have hmv : (A3.mulVec fun j => (c j : ℝ)) 0 = (w.x : ℝ) + (w.y : ℝ) * r1 + (w.z : ℝ) * r1 ^ 2 := by
        simp [A3, V3, B3, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [hmv] at hb0
      have hev : ‖eval3Z w cr.t1‖ = |(w.x : ℝ) + (w.y : ℝ) * r1 + (w.z : ℝ) * r1 ^ 2| := by
        rw [ht1]
        have : eval3Z w (r1 : ℂ) = (((w.x : ℝ) + (w.y : ℝ) * r1 + (w.z : ℝ) * r1 ^ 2 : ℝ) : ℂ) := by
          dsimp [eval3Z, eval3C, Vec3.map]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      rw [hev]
      have hrp : 0 < S3 * Real.sqrt γ1 := by have := hγ_pos.1; positivity
      have hsq : |(w.x : ℝ) + (w.y : ℝ) * r1 + (w.z : ℝ) * r1 ^ 2| ^ 2 ≤ (S3 * Real.sqrt γ1) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hrp]; exact hb0.le)
      rw [mul_pow, Real.sq_sqrt hγ_pos.1.le] at hsq
      have : 0 ≤ S3 ^ 2 * γ1 := by have := hγ_pos.1; positivity
      linarith
    · let w : Vec3 ℤ := ⟨(u1 : ℤ) * c 0 - r0 * c 1, c 1 - r0 * c 2, c 2⟩
      have hb1 := hc_box 1; dsimp [r_vec] at hb1
      have hmv : (A3.mulVec fun j => (c j : ℝ)) 1 = (w.x : ℝ) + (w.y : ℝ) * r2 + (w.z : ℝ) * r2 ^ 2 := by
        simp [A3, V3, B3, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [hmv] at hb1
      have hev : ‖eval3Z w cr.t2‖ = |(w.x : ℝ) + (w.y : ℝ) * r2 + (w.z : ℝ) * r2 ^ 2| := by
        rw [ht2]
        have : eval3Z w (r2 : ℂ) = (((w.x : ℝ) + (w.y : ℝ) * r2 + (w.z : ℝ) * r2 ^ 2 : ℝ) : ℂ) := by
          dsimp [eval3Z, eval3C, Vec3.map]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      rw [hev]
      have hrp : 0 < S3 * Real.sqrt γ2 := by have := hγ_pos.2.1; positivity
      have hsq : |(w.x : ℝ) + (w.y : ℝ) * r2 + (w.z : ℝ) * r2 ^ 2| ^ 2 ≤ (S3 * Real.sqrt γ2) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hrp]; exact hb1.le)
      rw [mul_pow, Real.sq_sqrt hγ_pos.2.1.le] at hsq
      have : 0 ≤ S3 ^ 2 * γ2 := by have := hγ_pos.2.1; positivity
      linarith
    · let w : Vec3 ℤ := ⟨(u1 : ℤ) * c 0 - r0 * c 1, c 1 - r0 * c 2, c 2⟩
      have hb2 := hc_box 2; dsimp [r_vec] at hb2
      have hmv : (A3.mulVec fun j => (c j : ℝ)) 2 = (w.x : ℝ) + (w.y : ℝ) * r3 + (w.z : ℝ) * r3 ^ 2 := by
        simp [A3, V3, B3, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [hmv] at hb2
      have hev : ‖eval3Z w cr.t3‖ = |(w.x : ℝ) + (w.y : ℝ) * r3 + (w.z : ℝ) * r3 ^ 2| := by
        rw [ht3]
        have : eval3Z w (r3 : ℂ) = (((w.x : ℝ) + (w.y : ℝ) * r3 + (w.z : ℝ) * r3 ^ 2 : ℝ) : ℂ) := by
          dsimp [eval3Z, eval3C, Vec3.map]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      rw [hev]
      have hrp : 0 < S3 * Real.sqrt γ3 := by have := hγ_pos.2.2; positivity
      have hsq : |(w.x : ℝ) + (w.y : ℝ) * r3 + (w.z : ℝ) * r3 ^ 2| ^ 2 ≤ (S3 * Real.sqrt γ3) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hrp]; exact hb2.le)
      rw [mul_pow, Real.sq_sqrt hγ_pos.2.2.le] at hsq
      have : 0 ≤ S3 ^ 2 * γ3 := by have := hγ_pos.2.2; positivity
      linarith
  · let V3 : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, r1, r1 ^ 2], ![1, a, a ^ 2 - b ^ 2], ![0, b, 2 * a * b]]
    have hdet_V3 : V3.det = b * ((a - r1) ^ 2 + b ^ 2) := by
      simp [V3, Matrix.det_fin_three]; ring
    have hdet_V3_pos : 0 < V3.det := by
      rw [hdet_V3]; exact mul_pos hb_pos (by nlinarith [sq_nonneg (a - r1)])
    have hvand_c : (2 * V3.det) ^ 2 = -(g.discr : ℝ) := by
      have hC := cr.vandermonde_sq
      rw [ht1, ht2, ht3] at hC
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI4 : Complex.I ^ 4 = 1 := by
        rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, hI2]; norm_num
      have hI6 : Complex.I ^ 6 = -1 := by
        rw [show Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 by ring, hI2]; norm_num
      have hC_eq : (((-4 * (b * ((a - r1) ^ 2 + b ^ 2)) ^ 2 : ℝ) : ℂ)) = (g.discr : ℂ) := by
        rw [← hC]; push_cast
        ring_nf; simp only [hI2, hI4, hI6]; ring
      have hR : -4 * (b * ((a - r1) ^ 2 + b ^ 2)) ^ 2 = (g.discr : ℝ) := by exact_mod_cast hC_eq
      rw [hdet_V3]; linarith
    have habs_V3 : |V3.det| ≤ sd3 := by
      rw [abs_of_pos hdet_V3_pos]
      have hsq_eq : (2 * V3.det) ^ 2 = sd3 ^ 2 := by
        rw [hsd3_sq, abs_of_nonpos (by linarith [sq_nonneg (2 * V3.det), hvand_c]), hvand_c]
      have h2eq : 2 * V3.det = sd3 :=
        (sq_eq_sq₀ (by positivity) hsd3_pos.le).mp hsq_eq
      linarith
    let A3 : Matrix (Fin 3) (Fin 3) ℝ := V3 * B3
    have hdet_A3_le : |A3.det| ≤ sd3 * (u1 : ℝ) := by
      rw [Matrix.det_mul, abs_mul, hdet_B3, abs_of_pos hdet_V3_pos,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by simpa [abs_of_pos hdet_V3_pos] using habs_V3)
        (Nat.cast_nonneg _)
    have hdet_ne : A3.det ≠ 0 := by
      rw [Matrix.det_mul, hdet_B3]
      exact mul_ne_zero hdet_V3_pos.ne' (Nat.cast_ne_zero.mpr hu1.ne')
    have hnorm_t23 : ∀ u : Vec3 ℤ,
        ‖eval3Z u cr.t2‖ ^ 2 =
          ((u.x : ℝ) + (u.y : ℝ) * a + (u.z : ℝ) * (a ^ 2 - b ^ 2)) ^ 2 +
            ((u.y : ℝ) * b + (u.z : ℝ) * (2 * a * b)) ^ 2 ∧
        ‖eval3Z u cr.t3‖ = ‖eval3Z u cr.t2‖ := fun u => by
      have he2 : eval3Z u cr.t2 =
          (((u.x : ℝ) + (u.y : ℝ) * a + (u.z : ℝ) * (a ^ 2 - b ^ 2) : ℝ) : ℂ) +
            (((u.y : ℝ) * b + (u.z : ℝ) * (2 * a * b) : ℝ) : ℂ) * Complex.I := by
        rw [ht2]; dsimp [eval3Z, eval3C, Vec3.map]; push_cast
        linear_combination (u.z : ℂ) * (b : ℂ) ^ 2 * Complex.I_sq
      have he3 : eval3Z u cr.t3 = (starRingEnd ℂ) (eval3Z u cr.t2) := by
        rw [he2, ht3]; dsimp [eval3Z, eval3C, Vec3.map]
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        linear_combination (u.z : ℂ) * (b : ℂ) ^ 2 * Complex.I_sq
      refine ⟨?_, by rw [he3, RCLike.norm_conj]⟩
      rw [he2, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    let γ1 := ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖
    let γ2 := ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖
    have hγ3_eq : ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖ = γ2 := (hnorm_t23 ⟨x, -y, 0⟩).2
    let r_vec : Fin 3 → ℝ := ![S3 * Real.sqrt γ1, S3 * Real.sqrt γ2, S3 * Real.sqrt γ2]
    have hr_pos : ∀ i, 0 < r_vec i := fun i => by
      fin_cases i <;> [have := hγ_pos.1; have := hγ_pos.2.1; have := hγ_pos.2.1] <;>
        (dsimp [r_vec]; positivity)
    have hvol : |A3.det| < ∏ i : Fin 3, r_vec i := by
      rw [Fin.prod_univ_three]; dsimp [r_vec]
      have hsqrt_prod : Real.sqrt γ1 * Real.sqrt γ2 * Real.sqrt γ2 =
          Real.sqrt (D_star : ℝ) * (u1 : ℝ) := by
        have hprod12 : γ1 * γ2 * γ2 = (D_star : ℝ) * (u1 : ℝ) ^ 2 := by
          simpa [γ1, γ2, hγ3_eq] using hprod_norms
        rw [← Real.sqrt_mul hγ_pos.1.le, ← Real.sqrt_mul (mul_nonneg hγ_pos.1.le hγ_pos.2.1.le),
          hprod12, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
      have hD1 : (1 : ℝ) ≤ Real.sqrt (D_star : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast hD)
      calc |A3.det|
        _ ≤ sd3 * (u1 : ℝ) := hdet_A3_le
        _ < S3 ^ 3 * (u1 : ℝ) := mul_lt_mul_of_pos_right hS3_cube (Nat.cast_pos.mpr hu1)
        _ ≤ S3 ^ 3 * (Real.sqrt (D_star : ℝ) * (u1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _) hD1) (by positivity)
        _ = (S3 * Real.sqrt γ1) * (S3 * Real.sqrt γ2) * (S3 * Real.sqrt γ2) := by
            rw [← hsqrt_prod]; ring
    obtain ⟨c, hc_ne, hc_box⟩ := minkowski_linear_forms A3 r_vec hdet_ne hr_pos hvol
    have hc_or : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hc_ne (funext fun i => by fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2])
    let w : Vec3 ℤ := ⟨(u1 : ℤ) * c 0 - r0 * c 1, c 1 - r0 * c 2, c 2⟩
    have hw2_bound : ‖eval3Z w cr.t2‖ ^ 2 ≤ 2 * S3 ^ 2 * γ2 := by
      rw [(hnorm_t23 w).1]
      have hb1 := hc_box 1; have hb2 := hc_box 2; dsimp [r_vec] at hb1 hb2
      have hmv1 : (A3.mulVec fun j => (c j : ℝ)) 1 =
          (w.x : ℝ) + (w.y : ℝ) * a + (w.z : ℝ) * (a ^ 2 - b ^ 2) := by
        simp [A3, V3, B3, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      have hmv2 : (A3.mulVec fun j => (c j : ℝ)) 2 =
          (w.y : ℝ) * b + (w.z : ℝ) * (2 * a * b) := by
        simp [A3, V3, B3, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [hmv1] at hb1; rw [hmv2] at hb2
      have hrp : 0 < S3 * Real.sqrt γ2 := by have := hγ_pos.2.1; positivity
      have hs1 : ((w.x : ℝ) + (w.y : ℝ) * a + (w.z : ℝ) * (a ^ 2 - b ^ 2)) ^ 2 ≤
          (S3 * Real.sqrt γ2) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hrp]; exact hb1.le)
      have hs2 : ((w.y : ℝ) * b + (w.z : ℝ) * (2 * a * b)) ^ 2 ≤
          (S3 * Real.sqrt γ2) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hrp]; exact hb2.le)
      rw [mul_pow, Real.sq_sqrt hγ_pos.2.1.le] at hs1 hs2
      linarith
    refine ⟨c 0, c 1, c 2, hc_or, ?_, hw2_bound, ?_⟩
    · have hb0 := hc_box 0; dsimp [r_vec] at hb0
      have hmv0 : (A3.mulVec fun j => (c j : ℝ)) 0 =
          (w.x : ℝ) + (w.y : ℝ) * r1 + (w.z : ℝ) * r1 ^ 2 := by
        simp [A3, V3, B3, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [hmv0] at hb0
      have hev : ‖eval3Z w cr.t1‖ = |(w.x : ℝ) + (w.y : ℝ) * r1 + (w.z : ℝ) * r1 ^ 2| := by
        rw [ht1]
        have : eval3Z w (r1 : ℂ) = (((w.x : ℝ) + (w.y : ℝ) * r1 + (w.z : ℝ) * r1 ^ 2 : ℝ) : ℂ) := by
          dsimp [eval3Z, eval3C, Vec3.map]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      rw [hev]
      have hrp : 0 < S3 * Real.sqrt γ1 := by have := hγ_pos.1; positivity
      have hsq : |(w.x : ℝ) + (w.y : ℝ) * r1 + (w.z : ℝ) * r1 ^ 2| ^ 2 ≤ (S3 * Real.sqrt γ1) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hrp]; exact hb0.le)
      rw [mul_pow, Real.sq_sqrt hγ_pos.1.le] at hsq
      have : 0 ≤ S3 ^ 2 * γ1 := by have := hγ_pos.1; positivity
      linarith
    · rw [(hnorm_t23 w).2, hγ3_eq]; exact hw2_bound

private lemma exists_bounded_multiplier_irred {g : CubicSpec} (hg : g.discr ≠ 0)
    (hirr : ∀ r : ℤ, g.evalPoly r ≠ 0) :
    ∃ C_g : ℕ, 1 ≤ C_g ∧ ∀ {x y : ℤ} {D_star u1 : ℕ},
      IsCoprime x y → 0 < D_star → 0 < u1 →
        g.norm3 ⟨x, -y, 0⟩ = (D_star : ℤ) * (u1 : ℤ) ^ 2 →
          ∃ (α z : Vec3 ℤ) (k : ℤ),
            0 < g.norm3 α ∧ α.maxAbs ≤ C_g * D_star ∧ k ≠ 0 ∧
            (⟨x, -y, 0⟩ : Vec3 ℤ).smul (k ^ 2) = g.mul3 α (g.mul3 z z) := by
  let cr := Classical.choice g.exists_roots
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := cr.exists_inv_embed_bound hg
  let S3 : ℝ := 1 + Real.sqrt |(g.discr : ℝ)|
  let C_real : ℝ := C_inv * (4 * S3 ^ 4)
  let C_g : ℕ := 1 + ⌈C_real⌉₊
  refine ⟨C_g, by dsimp [C_g]; omega, ?_⟩
  intro x y D_star u1 hcop hD hu1 hnorm_eq
  let M_val : ℤ := g.norm3 ⟨x, -y, 0⟩
  have hu1_dvd : ((u1 : ℤ) ^ 2) ∣ M_val := ⟨(D_star : ℤ), by dsimp [M_val]; rw [hnorm_eq, mul_comm]⟩
  have hcop_My : IsCoprime M_val y := by
    obtain ⟨a, b, hab⟩ := hcop.pow_left (m := 3)
    refine ⟨a, b - a * (g.a2 * x ^ 2 + g.a1 * x * y + g.a0 * y ^ 2), ?_⟩
    dsimp [M_val, norm3]
    linear_combination hab
  have hcop_yu : IsCoprime y ((u1 : ℤ) ^ 2) := by
    obtain ⟨q, hq⟩ := hu1_dvd
    obtain ⟨a, b, hab⟩ := hcop_My
    exact ⟨b, a * q, by rw [hq] at hab; linear_combination hab⟩
  obtain ⟨y_inv, k_bez, hbez⟩ := hcop_yu
  let r0 : ℤ := x * y_inv
  have hA_dvd : ((u1 : ℤ) ^ 2) ∣ (x - y * r0) :=
    ⟨x * k_bez, by dsimp [r0]; linear_combination -x * hbez⟩
  have hB_dvd : ((u1 : ℤ) ^ 2) ∣ g.evalPoly r0 := by
    have hy3_ev : ((u1 : ℤ) ^ 2) ∣ y ^ 3 * g.evalPoly r0 := by
      have hdiff : y ^ 3 * g.evalPoly r0 - M_val =
          -(x - y * r0) * (x ^ 2 + x * y * r0 + y ^ 2 * r0 ^ 2 +
            g.a2 * y * (x + y * r0) + g.a1 * y ^ 2) := by
        dsimp [evalPoly, M_val, norm3]; ring
      have hd_diff : ((u1 : ℤ) ^ 2) ∣ (y ^ 3 * g.evalPoly r0 - M_val) := by
        rw [hdiff]; exact dvd_mul_of_dvd_left (dvd_neg.mpr hA_dvd) _
      have : y ^ 3 * g.evalPoly r0 = (y ^ 3 * g.evalPoly r0 - M_val) + M_val := by ring
      rw [this]; exact dvd_add hd_diff hu1_dvd
    obtain ⟨q1, hq1⟩ := hy3_ev
    refine ⟨y_inv ^ 3 * q1 +
      (3 * y_inv ^ 2 * y ^ 2 * k_bez + 3 * y_inv * y * k_bez ^ 2 * (u1 : ℤ) ^ 2 +
        k_bez ^ 3 * (u1 : ℤ) ^ 4) * g.evalPoly r0, ?_⟩
    have h1 : (y_inv * y + k_bez * (u1 : ℤ) ^ 2) ^ 3 * g.evalPoly r0 = g.evalPoly r0 := by
      rw [hbez, one_pow, one_mul]
    linear_combination -h1 + y_inv ^ 3 * hq1
  obtain ⟨c0, c1, c2, hc_or, hw1, hw2, hw3⟩ :=
    g.cubic_minkowski_step hg cr x y r0 D_star u1 hD hu1 hnorm_eq
  let w : Vec3 ℤ := ⟨(u1 : ℤ) * c0 - r0 * c1, c1 - r0 * c2, c2⟩
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hz : c2 = 0 := congrArg Vec3.z hw0
    have hy_w : c1 - r0 * c2 = 0 := congrArg Vec3.y hw0
    rw [hz, mul_zero, sub_zero] at hy_w
    have hx_w : (u1 : ℤ) * c0 - r0 * c1 = 0 := congrArg Vec3.x hw0
    rw [hy_w, mul_zero, sub_zero] at hx_w
    have hc0 : c0 = 0 := (mul_eq_zero.mp hx_w).resolve_left (Nat.cast_ne_zero.mpr hu1.ne')
    exact hc_or.elim (fun h => h hc0) (fun h => h.elim (fun h1 => h1 hy_w) (fun h2 => h2 hz))
  have hnw_ne : g.norm3 w ≠ 0 := g.norm3_ne_zero_of_no_int_root hirr hw_ne
  obtain ⟨⟨αx, hαx⟩, ⟨αy, hαy⟩, ⟨αz, hαz⟩⟩ :=
    g.cubic_sublattice_dvd u1 x y r0 c0 c1 c2 hA_dvd hB_dvd
  let α : Vec3 ℤ := ⟨αx, αy, αz⟩
  let z : Vec3 ℤ := w.smul (u1 : ℤ)
  let k : ℤ := g.norm3 w
  have hα_scale : α.smul ((u1 : ℤ) ^ 2) = g.mul3 ⟨x, -y, 0⟩ (g.mul3 (g.adj3 w) (g.adj3 w)) :=
    Vec3.ext hαx.symm hαy.symm hαz.symm
  refine ⟨α, z, k, ?_, ?_, hnw_ne, ?_⟩
  · have hnorm_scale := congrArg g.norm3 hα_scale
    rw [g.norm3_smul, g.norm3_mul3, g.norm3_mul3, g.norm3_adj3, hnorm_eq] at hnorm_scale
    have hu6_pos : 0 < ((u1 : ℤ) ^ 2) ^ 3 := pow_pos (pow_pos (Nat.cast_pos.mpr hu1) 2) 3
    have hnw4_pos : 0 < (g.norm3 w) ^ 2 * (g.norm3 w) ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hnw_ne) (sq_pos_of_ne_zero hnw_ne)
    have hrhs_pos : 0 < (D_star : ℤ) * (u1 : ℤ) ^ 2 * ((g.norm3 w) ^ 2 * (g.norm3 w) ^ 2) :=
      mul_pos (by positivity) hnw4_pos
    exact pos_of_mul_pos_right (hnorm_scale.symm ▸ hrhs_pos) hu6_pos.le
  · have hprod_norms :
        ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖ * ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖ * ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖ =
          (D_star : ℝ) * (u1 : ℝ) ^ 2 := by
      have hC : g.norm3 ((⟨x, -y, 0⟩ : Vec3 ℤ).map (Int.castRingHom ℂ)) =
          eval3Z ⟨x, -y, 0⟩ cr.t1 * eval3Z ⟨x, -y, 0⟩ cr.t2 * eval3Z ⟨x, -y, 0⟩ cr.t3 :=
        cr.norm3_eq_prod _
      have hmap : ((g.norm3 ⟨x, -y, 0⟩ : ℤ) : ℂ) =
          g.norm3 ((⟨x, -y, 0⟩ : Vec3 ℤ).map (Int.castRingHom ℂ)) :=
        g.map_norm3 (Int.castRingHom ℂ) ⟨x, -y, 0⟩
      have hn := congrArg norm (hmap.trans hC)
      rw [norm_mul, norm_mul, hnorm_eq] at hn
      have hl : ‖(((D_star : ℤ) * (u1 : ℤ) ^ 2 : ℤ) : ℂ)‖ = (D_star : ℝ) * (u1 : ℝ) ^ 2 := by
        push_cast; rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      linarith
    have hadj := cr.eval3C_adj3 (w.map (Int.castRingHom ℂ))
    have hu2_pos : 0 < (u1 : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hu1) 2
    have hmap_fn : (fun n : ℤ => (n : ℂ)) = ⇑(Int.castRingHom ℂ) := rfl
    have hadj_map : (g.adj3 w).map (Int.castRingHom ℂ) = g.adj3 (w.map (Int.castRingHom ℂ)) := by
      ext <;> (dsimp [adj3, Vec3.map]; push_cast; ring)
    have hα_t1 : ‖eval3Z α cr.t1‖ ≤ 4 * S3 ^ 4 * (D_star : ℝ) := by
      have hev : ((u1 : ℂ) ^ 2) * eval3Z α cr.t1 =
          eval3Z ⟨x, -y, 0⟩ cr.t1 * (eval3Z w cr.t2) ^ 2 * (eval3Z w cr.t3) ^ 2 := by
        have hl : ((u1 : ℂ) ^ 2) * eval3Z α cr.t1 = eval3Z (α.smul ((u1 : ℤ) ^ 2)) cr.t1 := by
          dsimp [eval3Z, eval3C, Vec3.smul, Vec3.map]; push_cast; ring
        rw [hl, hα_scale]
        dsimp [eval3Z]
        rw [hmap_fn, g.map_mul3, g.map_mul3,
          g.eval3C_mul3 cr.root_eval_t1, g.eval3C_mul3 cr.root_eval_t1, hadj_map, hadj.1]
        ring
      have hn := congrArg norm hev
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast] at hn
      apply le_of_mul_le_mul_left _ hu2_pos
      rw [hn]
      have hm23 : ‖eval3Z w cr.t2‖ ^ 2 * ‖eval3Z w cr.t3‖ ^ 2 ≤
          (2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖) * (2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖) :=
        mul_le_mul hw2 hw3 (sq_nonneg _) (by positivity)
      calc ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖ * ‖eval3Z w cr.t2‖ ^ 2 * ‖eval3Z w cr.t3‖ ^ 2
        _ = ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖ * (‖eval3Z w cr.t2‖ ^ 2 * ‖eval3Z w cr.t3‖ ^ 2) := by ring
        _ ≤ ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖ *
              ((2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖) *
                (2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖)) :=
            mul_le_mul_of_nonneg_left hm23 (norm_nonneg _)
        _ = 4 * S3 ^ 4 *
              (‖eval3Z ⟨x, -y, 0⟩ cr.t1‖ * ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖ *
                ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖) := by ring
        _ = (u1 : ℝ) ^ 2 * (4 * S3 ^ 4 * (D_star : ℝ)) := by rw [hprod_norms]; ring
    have hα_t2 : ‖eval3Z α cr.t2‖ ≤ 4 * S3 ^ 4 * (D_star : ℝ) := by
      have hev : ((u1 : ℂ) ^ 2) * eval3Z α cr.t2 =
          eval3Z ⟨x, -y, 0⟩ cr.t2 * (eval3Z w cr.t3) ^ 2 * (eval3Z w cr.t1) ^ 2 := by
        have hl : ((u1 : ℂ) ^ 2) * eval3Z α cr.t2 = eval3Z (α.smul ((u1 : ℤ) ^ 2)) cr.t2 := by
          dsimp [eval3Z, eval3C, Vec3.smul, Vec3.map]; push_cast; ring
        rw [hl, hα_scale]
        dsimp [eval3Z]
        rw [hmap_fn, g.map_mul3, g.map_mul3,
          g.eval3C_mul3 cr.root_eval_t2, g.eval3C_mul3 cr.root_eval_t2, hadj_map, hadj.2.1]
        ring
      have hn := congrArg norm hev
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast] at hn
      apply le_of_mul_le_mul_left _ hu2_pos
      rw [hn]
      have hm31 : ‖eval3Z w cr.t3‖ ^ 2 * ‖eval3Z w cr.t1‖ ^ 2 ≤
          (2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖) * (2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖) :=
        mul_le_mul hw3 hw1 (sq_nonneg _) (by positivity)
      calc ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖ * ‖eval3Z w cr.t3‖ ^ 2 * ‖eval3Z w cr.t1‖ ^ 2
        _ = ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖ * (‖eval3Z w cr.t3‖ ^ 2 * ‖eval3Z w cr.t1‖ ^ 2) := by ring
        _ ≤ ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖ *
              ((2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖) *
                (2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖)) :=
            mul_le_mul_of_nonneg_left hm31 (norm_nonneg _)
        _ = 4 * S3 ^ 4 *
              (‖eval3Z ⟨x, -y, 0⟩ cr.t1‖ * ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖ *
                ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖) := by ring
        _ = (u1 : ℝ) ^ 2 * (4 * S3 ^ 4 * (D_star : ℝ)) := by rw [hprod_norms]; ring
    have hα_t3 : ‖eval3Z α cr.t3‖ ≤ 4 * S3 ^ 4 * (D_star : ℝ) := by
      have hev : ((u1 : ℂ) ^ 2) * eval3Z α cr.t3 =
          eval3Z ⟨x, -y, 0⟩ cr.t3 * (eval3Z w cr.t1) ^ 2 * (eval3Z w cr.t2) ^ 2 := by
        have hl : ((u1 : ℂ) ^ 2) * eval3Z α cr.t3 = eval3Z (α.smul ((u1 : ℤ) ^ 2)) cr.t3 := by
          dsimp [eval3Z, eval3C, Vec3.smul, Vec3.map]; push_cast; ring
        rw [hl, hα_scale]
        dsimp [eval3Z]
        rw [hmap_fn, g.map_mul3, g.map_mul3,
          g.eval3C_mul3 cr.root_eval_t3, g.eval3C_mul3 cr.root_eval_t3, hadj_map, hadj.2.2]
        ring
      have hn := congrArg norm hev
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast] at hn
      apply le_of_mul_le_mul_left _ hu2_pos
      rw [hn]
      have hm12 : ‖eval3Z w cr.t1‖ ^ 2 * ‖eval3Z w cr.t2‖ ^ 2 ≤
          (2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖) * (2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖) :=
        mul_le_mul hw1 hw2 (sq_nonneg _) (by positivity)
      calc ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖ * ‖eval3Z w cr.t1‖ ^ 2 * ‖eval3Z w cr.t2‖ ^ 2
        _ = ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖ * (‖eval3Z w cr.t1‖ ^ 2 * ‖eval3Z w cr.t2‖ ^ 2) := by ring
        _ ≤ ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖ *
              ((2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t1‖) *
                (2 * S3 ^ 2 * ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖)) :=
            mul_le_mul_of_nonneg_left hm12 (norm_nonneg _)
        _ = 4 * S3 ^ 4 *
              (‖eval3Z ⟨x, -y, 0⟩ cr.t1‖ * ‖eval3Z ⟨x, -y, 0⟩ cr.t2‖ *
                ‖eval3Z ⟨x, -y, 0⟩ cr.t3‖) := by ring
        _ = (u1 : ℝ) ^ 2 * (4 * S3 ^ 4 * (D_star : ℝ)) := by rw [hprod_norms]; ring
    have hmax_le : (α.maxAbs : ℝ) ≤ (C_g : ℝ) * (D_star : ℝ) := by
      calc (α.maxAbs : ℝ)
        _ ≤ C_inv * max ‖eval3Z α cr.t1‖ (max ‖eval3Z α cr.t2‖ ‖eval3Z α cr.t3‖) := hCinv α
        _ ≤ C_inv * (4 * S3 ^ 4 * (D_star : ℝ)) :=
            mul_le_mul_of_nonneg_left (max_le hα_t1 (max_le hα_t2 hα_t3)) hCinv_pos.le
        _ = C_real * (D_star : ℝ) := by dsimp [C_real]; ring
        _ ≤ (C_g : ℝ) * (D_star : ℝ) :=
            mul_le_mul_of_nonneg_right
              ((Nat.le_ceil C_real).trans (by dsimp [C_g]; push_cast; linarith))
              (Nat.cast_nonneg _)
    rw [← Nat.cast_mul] at hmax_le
    exact Nat.cast_le.mp hmax_le
  · have hscale_z : g.mul3 α (g.mul3 z z) = g.mul3 (α.smul ((u1 : ℤ) ^ 2)) (g.mul3 w w) := by
      calc g.mul3 α (g.mul3 (w.smul ↑u1) (w.smul ↑u1))
        _ = g.mul3 α ((g.mul3 w (w.smul ↑u1)).smul ↑u1) := by rw [g.mul3_smul_left _ w (w.smul ↑u1)]
        _ = g.mul3 α (((g.mul3 w w).smul ↑u1).smul ↑u1) := by rw [g.mul3_smul_right _ w w]
        _ = ((g.mul3 α (g.mul3 w w)).smul ↑u1).smul ↑u1 := by
              rw [g.mul3_smul_right, g.mul3_smul_right]
        _ = (g.mul3 α (g.mul3 w w)).smul ((u1 : ℤ) ^ 2) := by
              ext <;> (dsimp [Vec3.smul]; ring)
        _ = g.mul3 (α.smul ((u1 : ℤ) ^ 2)) (g.mul3 w w) := by rw [g.mul3_smul_left]
    have hpair : g.mul3 (g.mul3 (g.adj3 w) (g.adj3 w)) (g.mul3 w w) =
        g.mul3 (g.mul3 w (g.adj3 w)) (g.mul3 w (g.adj3 w)) := by
      calc g.mul3 (g.mul3 (g.adj3 w) (g.adj3 w)) (g.mul3 w w)
        _ = g.mul3 (g.adj3 w) (g.mul3 (g.adj3 w) (g.mul3 w w)) := g.mul3_assoc _ _ _
        _ = g.mul3 (g.adj3 w) (g.mul3 (g.mul3 (g.adj3 w) w) w) := by
              rw [← g.mul3_assoc (g.adj3 w) w w]
        _ = g.mul3 (g.adj3 w) (g.mul3 (g.mul3 w (g.adj3 w)) w) := by
              rw [g.mul3_comm (g.adj3 w) w]
        _ = g.mul3 (g.adj3 w) (g.mul3 w (g.mul3 w (g.adj3 w))) := by
              rw [g.mul3_comm (g.mul3 w (g.adj3 w)) w]
        _ = g.mul3 (g.mul3 (g.adj3 w) w) (g.mul3 w (g.adj3 w)) := (g.mul3_assoc _ _ _).symm
        _ = g.mul3 (g.mul3 w (g.adj3 w)) (g.mul3 w (g.adj3 w)) := by
              rw [g.mul3_comm (g.adj3 w) w]
    rw [hscale_z, hα_scale, g.mul3_assoc, hpair, g.mul3_adj3]
    exact Vec3.ext (by dsimp [k, mul3, Vec3.smul]; ring) (by dsimp [k, mul3, Vec3.smul]; ring)
      (by dsimp [k, mul3, Vec3.smul]; ring)

/-- Bounded square-class multiplier in the integral cubic order `ℤ[T]/(g(T))` of an étale `ℚ`-algebra (`disc(g) ≠ 0`). -/
lemma exists_bounded_multiplier {g : CubicSpec} (hg : g.discr ≠ 0) :
    ∃ C_g : ℕ, 1 ≤ C_g ∧ ∀ {x y : ℤ} {D_star u1 : ℕ},
      IsCoprime x y → 0 < D_star → 0 < u1 →
        g.norm3 ⟨x, -y, 0⟩ = (D_star : ℤ) * (u1 : ℤ) ^ 2 →
          ∃ (α z : Vec3 ℤ) (k : ℤ),
            0 < g.norm3 α ∧ α.maxAbs ≤ C_g * D_star ∧ k ≠ 0 ∧
            (⟨x, -y, 0⟩ : Vec3 ℤ).smul (k ^ 2) = g.mul3 α (g.mul3 z z) := by
  by_cases hroot : ∃ r1 : ℤ, g.evalPoly r1 = 0
  · obtain ⟨r1, hr1⟩ := hroot
    exact g.exists_bounded_multiplier_reducible hg r1 hr1
  · push Not at hroot
    exact g.exists_bounded_multiplier_irred hg hroot

end CubicSpec

/-! ## Descent theorem for separable binary cubic forms `F` with `0 < F.c3` -/

namespace BinaryCubic

/-- Anisotropic Minkowski square-class descent: for any separable `F : BinaryCubic` with `0 < F.c3`,
there exists `C_mult ≥ 1` depending only on `F` such that every primitive positive squareful-value
pair `p = (x, y)` of residual root `d = resRoot (F.eval p).natAbs` lies in the square-class of an
integral multiplier `α : Vec3 ℤ` with `0 < F.cubicSpec.norm3 α` and `α.maxAbs ≤ C_mult * d`. -/
theorem exists_bounded_multiplier {F : BinaryCubic} (hF : F.Separable) (hc3 : 0 < F.c3) :
    ∃ C_mult : ℕ, 1 ≤ C_mult ∧ ∀ {d : ℕ} {p : ℤ × ℤ},
      IsCoprime p.1 p.2 → 0 < F.eval p → Campana.Full 2 (F.eval p).natAbs →
        resRoot (F.eval p).natAbs = d →
          ∃ (α z : Vec3 ℤ) (k : ℤ),
            0 < F.cubicSpec.norm3 α ∧ α.maxAbs ≤ C_mult * d ∧ k ≠ 0 ∧
            (⟨F.c3 * p.1, -p.2, 0⟩ : Vec3 ℤ).smul (k ^ 2) =
              F.cubicSpec.mul3 α (F.cubicSpec.mul3 z z) := by
  let g := F.cubicSpec
  have hg : g.discr ≠ 0 := CubicSpec.cubicSpec_discr_ne hF hc3
  obtain ⟨C_g, hCg1, hDesc⟩ := g.exists_bounded_multiplier hg
  let C_mult : ℕ := F.c3.natAbs ^ 2 * C_g
  have hc3_nat : 1 ≤ F.c3.natAbs := Int.natAbs_pos.mpr hc3.ne'
  refine ⟨C_mult, by dsimp [C_mult]; nlinarith, ?_⟩
  intro d p hcop hpos hfull hd
  let N_val : ℕ := (F.eval p).natAbs
  have hN_pos : 0 < N_val := Int.natAbs_pos.mpr hpos.ne'
  have hN_cast : (N_val : ℤ) = F.eval p := Int.natAbs_of_nonneg hpos.le
  let u : ℕ := Campana.root 2 N_val
  have hdecomp : d ^ 3 * u ^ 2 = N_val := by
    rw [← hd]; exact decompose_squareful hN_pos hfull
  have hd_pos : 0 < d := by rw [← hd]; exact resRoot_pos N_val
  have hu_pos : 0 < u := by
    by_contra hu0
    have h0 : u = 0 := by omega
    rw [h0, zero_pow (by decide), mul_zero] at hdecomp
    omega
  let h0 : ℕ := Int.gcd F.c3 p.2
  have hh0_pos : 0 < h0 := Nat.gcd_pos_of_pos_left _ hc3_nat
  have hh0_le : h0 ≤ F.c3.natAbs := Nat.le_of_dvd hc3_nat (Nat.gcd_dvd_left _ _)
  obtain ⟨c3_red, hc3_eq⟩ := Int.gcd_dvd_left F.c3 p.2
  obtain ⟨y_star, hy_eq⟩ := Int.gcd_dvd_right F.c3 p.2
  have hc3_red_pos : 0 < c3_red :=
    pos_of_mul_pos_right (hc3_eq ▸ hc3) (Nat.cast_nonneg h0)
  let x_star : ℤ := c3_red * p.1
  have hcop_cy : IsCoprime c3_red y_star := by
    have hbez := Int.gcd_eq_gcd_ab F.c3 p.2
    refine ⟨Int.gcdA F.c3 p.2, Int.gcdB F.c3 p.2, ?_⟩
    have hh0_z : (h0 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hh0_pos.ne'
    apply mul_left_cancel₀ hh0_z
    have h1 : (h0 : ℤ) * (Int.gcdA F.c3 p.2 * c3_red + Int.gcdB F.c3 p.2 * y_star) =
        ((h0 : ℤ) * c3_red) * Int.gcdA F.c3 p.2 + ((h0 : ℤ) * y_star) * Int.gcdB F.c3 p.2 := by
      ring
    rw [h1, ← hc3_eq, ← hy_eq, ← hbez, mul_one]
  have hcop_py : IsCoprime p.1 y_star := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨a, b * (h0 : ℤ), by rw [hy_eq] at hab; linear_combination hab⟩
  have hcop_xy : IsCoprime x_star y_star := hcop_cy.mul_left hcop_py
  have hγ_smul : (⟨F.c3 * p.1, -p.2, 0⟩ : Vec3 ℤ) = (⟨x_star, -y_star, 0⟩ : Vec3 ℤ).smul (h0 : ℤ) := by
    dsimp [x_star]
    refine Vec3.ext ?_ ?_ (by simp [Vec3.smul])
    · dsimp [Vec3.smul]; rw [hc3_eq]; ring
    · dsimp [Vec3.smul]; rw [hy_eq]; ring
  let M_star : ℤ := g.norm3 ⟨x_star, -y_star, 0⟩
  have hM_eq1 : (h0 : ℤ) ^ 3 * M_star = (h0 : ℤ) ^ 2 * (c3_red ^ 2 * (d : ℤ) * ((d : ℤ) * (u : ℤ)) ^ 2) := by
    have hn := congrArg g.norm3 hγ_smul
    rw [g.norm3_smul, CubicSpec.norm3_linear, ← hN_cast, ← hdecomp] at hn
    dsimp [M_star]
    rw [hc3_eq] at hn
    push_cast at hn
    linear_combination -hn
  have hM_eq2 : (h0 : ℤ) * M_star = (d : ℤ) * (c3_red * (d : ℤ) * (u : ℤ)) ^ 2 := by
    have hh2_ne : (h0 : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hh0_pos.ne')
    apply mul_left_cancel₀ hh2_ne
    linear_combination hM_eq1
  have hM_pos : 0 < M_star := by
    have hrhs : 0 < (d : ℤ) * (c3_red * (d : ℤ) * (u : ℤ)) ^ 2 :=
      mul_pos (Nat.cast_pos.mpr hd_pos)
        (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hc3_red_pos.ne' (Nat.cast_ne_zero.mpr hd_pos.ne'))
          (Nat.cast_ne_zero.mpr hu_pos.ne')))
    exact pos_of_mul_pos_right (hM_eq2.symm ▸ hrhs) (Nat.cast_nonneg h0)
  let W : ℕ := c3_red.natAbs * d * u
  have hW_pos : 0 < W :=
    mul_pos (mul_pos (Int.natAbs_pos.mpr hc3_red_pos.ne') hd_pos) hu_pos
  have hM_nat : h0 * M_star.natAbs = d * W ^ 2 := by
    have hZ : ((h0 * M_star.natAbs : ℕ) : ℤ) = ((d * W ^ 2 : ℕ) : ℤ) := by
      push_cast [W]
      rw [abs_of_pos hc3_red_pos, abs_of_pos hM_pos]
      linear_combination hM_eq2
    exact Int.ofNat.inj hZ
  let g1 : ℕ := Nat.gcd W h0
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left h0 hW_pos
  have hg1_le : g1 ≤ F.c3.natAbs := (Nat.le_of_dvd hh0_pos (Nat.gcd_dvd_right W h0)).trans hh0_le
  let u1 : ℕ := W / g1
  let h1 : ℕ := h0 / g1
  have hW_div : g1 * u1 = W := Nat.mul_div_cancel' (Nat.gcd_dvd_left W h0)
  have hh0_div : g1 * h1 = h0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right W h0)
  have hu1_pos : 0 < u1 := by
    refine Nat.pos_of_ne_zero fun hz => ?_
    rw [hz, mul_zero] at hW_div
    exact hW_pos.ne hW_div
  have hh1_pos : 0 < h1 := by
    refine Nat.pos_of_ne_zero fun hz => ?_
    rw [hz, mul_zero] at hh0_div
    exact hh0_pos.ne hh0_div
  have hcop_u1h1 : Nat.Coprime u1 h1 := by
    have hg_eq : Nat.gcd (g1 * u1) (g1 * h1) = g1 * 1 := by
      rw [hW_div, hh0_div, mul_one]
    rw [Nat.gcd_mul_left] at hg_eq
    exact Nat.mul_left_cancel hg1_pos hg_eq
  have hM_nat2 : h1 * M_star.natAbs = (g1 * d) * u1 ^ 2 := by
    apply Nat.mul_left_cancel hg1_pos
    calc g1 * (h1 * M_star.natAbs)
      _ = (g1 * h1) * M_star.natAbs := by ring
      _ = d * W ^ 2 := by rw [hh0_div, hM_nat]
      _ = d * (g1 * u1) ^ 2 := by rw [hW_div]
      _ = g1 * ((g1 * d) * u1 ^ 2) := by ring
  have hu1_sq_dvd : u1 ^ 2 ∣ M_star.natAbs := by
    refine (hcop_u1h1.pow_left 2).dvd_of_dvd_mul_left ?_
    exact ⟨g1 * d, by rw [hM_nat2, mul_comm]⟩
  obtain ⟨D_star, hD_eq⟩ := hu1_sq_dvd
  have hD_pos : 0 < D_star := by
    by_contra h0'; have hz : D_star = 0 := by omega
    rw [hz, mul_zero] at hD_eq
    exact (Int.natAbs_pos.mpr hM_pos.ne').ne' hD_eq
  have hD_le : D_star ≤ F.c3.natAbs * d := by
    have hh1D : h1 * D_star = g1 * d := by
      apply Nat.mul_right_cancel (pow_pos hu1_pos 2)
      calc (h1 * D_star) * u1 ^ 2
        _ = h1 * (u1 ^ 2 * D_star) := by ring
        _ = h1 * M_star.natAbs := by rw [← hD_eq]
        _ = (g1 * d) * u1 ^ 2 := hM_nat2
    calc D_star
      _ ≤ h1 * D_star := Nat.le_mul_of_pos_left _ hh1_pos
      _ = g1 * d := hh1D
      _ ≤ F.c3.natAbs * d := Nat.mul_le_mul_right _ hg1_le
  have hM_norm : g.norm3 ⟨x_star, -y_star, 0⟩ = (D_star : ℤ) * (u1 : ℤ) ^ 2 := by
    have hM_abs : (M_star.natAbs : ℤ) = M_star := Int.natAbs_of_nonneg hM_pos.le
    calc g.norm3 ⟨x_star, -y_star, 0⟩
      _ = (M_star.natAbs : ℤ) := hM_abs.symm
      _ = ((u1 ^ 2 * D_star : ℕ) : ℤ) := by rw [hD_eq]
      _ = (D_star : ℤ) * (u1 : ℤ) ^ 2 := by push_cast; ring
  obtain ⟨α0, z, k, hα0_pos, hα0_max, hk_ne, hα0_eq⟩ :=
    hDesc hcop_xy hD_pos hu1_pos hM_norm
  refine ⟨α0.smul (h0 : ℤ), z, k, ?_, ?_, hk_ne, ?_⟩
  · rw [g.norm3_smul]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hh0_pos) 3) hα0_pos
  · rw [CubicSpec.maxAbs_smul, Int.natAbs_natCast]
    calc h0 * α0.maxAbs
      _ ≤ F.c3.natAbs * (C_g * D_star) := Nat.mul_le_mul hh0_le hα0_max
      _ ≤ F.c3.natAbs * (C_g * (F.c3.natAbs * d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD_le)
      _ = C_mult * d := by dsimp [C_mult]; ring
  · rw [hγ_smul]
    have hlhs : ((⟨x_star, -y_star, 0⟩ : Vec3 ℤ).smul (h0 : ℤ)).smul (k ^ 2) =
        ((⟨x_star, -y_star, 0⟩ : Vec3 ℤ).smul (k ^ 2)).smul (h0 : ℤ) := by
      ext <;> (dsimp [Vec3.smul]; ring)
    rw [hlhs, hα0_eq, g.mul3_smul_left]

end BinaryCubic

end BinaryCubicCampana
