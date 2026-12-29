module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Pi

/-!
# Compatible prime-power coordinate lifting

The positive prime-power level convention and the existing common finite
Kummer lifting induction used in the elliptic regulator arguments. The
level-zero and successive-level computation rules are definitional; the
mathematical level is ℓ^(n+1).
The lifting theorem works with an arbitrary group, a descending sequence
of subgroups and compatible finite additive coordinate maps satisfying
the explicitly stated identities.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- Prime-power level `ellLvl ℓ 0 = ℓ` (definitionally!), `ellLvl ℓ (n + 1) = ellLvl ℓ n * ℓ`. -/
abbrev ellLvl (ℓ : ℕ) : ℕ → ℕ
  | 0 => ℓ
  | n + 1 => ellLvl ℓ n * ℓ

@[simp] theorem ellLvl_zero (ℓ : ℕ) : ellLvl ℓ 0 = ℓ := rfl

@[simp] theorem ellLvl_succ (ℓ n : ℕ) : ellLvl ℓ (n + 1) = ellLvl ℓ n * ℓ := rfl

theorem ellLvl_eq_pow (ℓ : ℕ) : ∀ n : ℕ, ellLvl ℓ n = ℓ ^ (n + 1)
  | 0 => by simp [ellLvl]
  | n + 1 => by rw [ellLvl_succ, ellLvl_eq_pow ℓ n, ← pow_succ]

theorem ellLvl_ne_zero {ℓ : ℕ} (h : ℓ ≠ 0) : ∀ n : ℕ, ellLvl ℓ n ≠ 0
  | 0 => h
  | n + 1 => mul_ne_zero (ellLvl_ne_zero h n) h

instance instNeZeroEllLvl {ℓ : ℕ} [NeZero ℓ] (n : ℕ) : NeZero (ellLvl ℓ n) :=
  ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩

theorem ellLvl_pos {ℓ : ℕ} (h : 0 < ℓ) (n : ℕ) : 0 < ellLvl ℓ n := by
  rw [ellLvl_eq_pow]; exact pow_pos h (n + 1)

theorem ellLvl_dvd_succ (ℓ n : ℕ) : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) :=
  dvd_mul_right _ _

theorem ellLvl_dvd_zero (ℓ : ℕ) : ∀ n : ℕ, ℓ ∣ ellLvl ℓ n
  | 0 => dvd_rfl
  | n + 1 => dvd_mul_of_dvd_left (ellLvl_dvd_zero ℓ n) ℓ

theorem ellLvl_dvd_sq (ℓ n : ℕ) : ellLvl ℓ (n + 1) ∣ ellLvl ℓ n * ellLvl ℓ n := by
  rw [ellLvl_succ]
  exact Nat.mul_dvd_mul_left (ellLvl ℓ n) (ellLvl_dvd_zero ℓ n)

/-- The compatible finite-level vector lifting step in the generalized
Bashmakov–Sah argument. Surjectivity modulo the first level on each
deeper subgroup lifts to its own finite level through the compatible
maps, the subgroup inclusions and the additive/power identities. -/
theorem compatible_kummerVector_surjective {ℓ : ℕ} [NeZero ℓ] {r : ℕ}
    {G : Type*} [Group G] (H_sub : ℕ → Subgroup G)
    (kumVec : ∀ n : ℕ, G → Fin r → (Fin 2 → ZMod (ellLvl ℓ n)))
    (hH_desc : ∀ {k m : ℕ}, k ≤ m → ∀ {g : G}, g ∈ H_sub m → g ∈ H_sub k)
    (hkumVec_H_add : ∀ (n : ℕ) {h₁ : G} (h₂ : G), h₁ ∈ H_sub n →
      kumVec n (h₁ * h₂) = kumVec n h₁ + kumVec n h₂)
    (hkumVec_H_pow : ∀ (n : ℕ) {h : G}, h ∈ H_sub n → ∀ m : ℕ,
      kumVec n (h ^ m) = m • kumVec n h)
    (hkumVec_compat : ∀ (n : ℕ) (g : G) (i : Fin r) (j : Fin 2),
      (kumVec (n + 1) g i j).cast = kumVec n g i j)
    (hsurj_level0 : ∀ n : ℕ, ∀ target : Fin r → (Fin 2 → ZMod ℓ),
      ∃ h ∈ H_sub n, kumVec 0 h = target) :
    ∀ (n : ℕ) (target : Fin r → (Fin 2 → ZMod (ellLvl ℓ n))),
      ∃ h ∈ H_sub n, kumVec n h = target := by
  intro n
  have hstep_ind : ∀ (k : ℕ), k ≤ n →
      ∀ target : Fin r → (Fin 2 → ZMod (ellLvl ℓ k)),
        ∃ h ∈ H_sub n, kumVec k h = target := by
    intro k hk_le
    induction k with
    | zero => exact hsurj_level0 n
    | succ k ih =>
      intro target
      have hk_le' : k ≤ n := Nat.le_of_succ_le hk_le
      let target_lo : Fin r → (Fin 2 → ZMod (ellLvl ℓ k)) := fun i b ↦ (target i b).cast
      obtain ⟨h₀, hh₀_mem, hh₀_eq⟩ := ih hk_le' target_lo
      let diff_hi : Fin r → (Fin 2 → ZMod (ellLvl ℓ (k + 1))) := target - kumVec (k + 1) h₀
      have hdiff_dvd : ∀ (i : Fin r) (b : Fin 2), ellLvl ℓ k ∣ (diff_hi i b).val := by
        intro i b
        have hc0 : ((diff_hi i b).cast : ZMod (ellLvl ℓ k)) = 0 := by
          dsimp [diff_hi]
          have hcast_sub : ((target i b - kumVec (k + 1) h₀ i b).cast : ZMod (ellLvl ℓ k)) =
              (target i b).cast - (kumVec (k + 1) h₀ i b).cast :=
            map_sub (ZMod.castHom (ellLvl_dvd_succ ℓ k) (ZMod (ellLvl ℓ k))) _ _
          rw [hcast_sub, hkumVec_compat k h₀ i b]
          have hlo := congrFun (congrFun hh₀_eq i) b
          dsimp [target_lo] at hlo
          rw [hlo, sub_self]
        rwa [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hc0
      let u : Fin r → (Fin 2 → ZMod ℓ) :=
        fun i b ↦ (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ZMod ℓ)
      obtain ⟨h₁, hh₁_mem, hh₁_eq⟩ := hsurj_level0 n u
      have hh₀_k1 : h₀ ∈ H_sub (k + 1) := hH_desc hk_le hh₀_mem
      have hh₁_k1 : h₁ ∈ H_sub (k + 1) := hH_desc hk_le hh₁_mem
      refine ⟨h₀ * h₁ ^ (ellLvl ℓ k),
        (H_sub n).mul_mem hh₀_mem ((H_sub n).pow_mem hh₁_mem _), ?_⟩
      rw [hkumVec_H_add (k + 1) _ hh₀_k1, hkumVec_H_pow (k + 1) hh₁_k1]
      have hcast_0 : ∀ (i : Fin r) (b : Fin 2),
          ((kumVec (k + 1) h₁ i b).cast : ZMod ℓ) = u i b := by
        have hdesc_kum : ∀ (m : ℕ) (i : Fin r) (b : Fin 2),
            ((kumVec m h₁ i b).cast : ZMod ℓ) = kumVec 0 h₁ i b := by
          intro m
          induction m with
          | zero => intro i b; exact ZMod.cast_id ℓ (kumVec 0 h₁ i b)
          | succ m ihm =>
            intro i b
            have hcomp : ((kumVec (m + 1) h₁ i b).cast : ZMod ℓ) =
                (((kumVec (m + 1) h₁ i b).cast : ZMod (ellLvl ℓ m)).cast : ZMod ℓ) := by
              simpa only [RingHom.comp_apply, ZMod.castHom_apply] using
                (DFunLike.congr_fun
                  (ZMod.castHom_comp (ellLvl_dvd_zero ℓ m) (ellLvl_dvd_succ ℓ m))
                  (kumVec (m + 1) h₁ i b)).symm
            rw [hcomp, hkumVec_compat m h₁ i b, ihm i b]
        intro i b; rw [hdesc_kum (k + 1) i b, hh₁_eq]
      have hpow_eq : (ellLvl ℓ k) • kumVec (k + 1) h₁ = diff_hi := by
        ext i b
        simp only [Pi.smul_apply, nsmul_eq_mul]
        have hc_eq := hcast_0 i b
        dsimp [u] at hc_eq; rw [ZMod.cast_eq_val] at hc_eq
        have hdvd_ell : (ℓ : ℤ) ∣
            (((kumVec (k + 1) h₁ i b).val : ℤ) -
              (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ)) := by
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp ?_
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
          exact sub_eq_zero.mpr hc_eq
        obtain ⟨q_z, hq_z⟩ := hdvd_ell
        have hmul_z : ((ellLvl ℓ k : ℕ) : ℤ) * ((kumVec (k + 1) h₁ i b).val : ℤ) -
            ((diff_hi i b).val : ℤ) = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) * q_z := by
          have hdiv_z : ((ellLvl ℓ k : ℕ) : ℤ) *
              (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ) = ((diff_hi i b).val : ℤ) := by
            exact_mod_cast Nat.mul_div_cancel' (hdiff_dvd i b)
          have hpow_z : ((ellLvl ℓ k : ℕ) : ℤ) * (ℓ : ℤ) = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) := by
            exact_mod_cast (ellLvl_succ ℓ k).symm
          calc ((ellLvl ℓ k : ℕ) : ℤ) * ((kumVec (k + 1) h₁ i b).val : ℤ) -
                ((diff_hi i b).val : ℤ)
              = ((ellLvl ℓ k : ℕ) : ℤ) *
                  (((kumVec (k + 1) h₁ i b).val : ℤ) -
                    (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ)) := by
                  rw [mul_sub, hdiv_z]
            _ = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) * q_z := by
                  rw [hq_z, ← mul_assoc, hpow_z]
        have hzero_zmod : (((ellLvl ℓ k : ℕ) : ZMod (ellLvl ℓ (k + 1))) *
            kumVec (k + 1) h₁ i b) - diff_hi i b = 0 := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (ellLvl ℓ (k + 1))).mpr ⟨q_z, hmul_z⟩
          push_cast at hz
          simpa only [ZMod.natCast_zmod_val] using hz
        exact sub_eq_zero.mp hzero_zmod
      rw [hpow_eq]
      exact (add_comm (kumVec (k + 1) h₀) diff_hi).trans
        (sub_add_cancel target (kumVec (k + 1) h₀))
  exact hstep_ind n le_rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic
