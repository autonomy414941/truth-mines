import TruthMines.BoussinesqPlaneBlowup.ImproveScale

/-!
# Bounds for all derivatives of time jets at one label

The second time derivative of a jet may have a weaker kind of bound than the jet itself.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace TruthMines.BoussinesqPlaneBlowup.Improve

variable {τ P : ℝ} {a : ℝ × ℝ} {S S₂ S' S₂' : ℝ → (ℝ → ℝ) → Prop} {k k' C C' : ℕ} {f g : Jet τ}

theorem d1_add (x y : Jet τ) : d1 (x + y) = d1 x + d1 y := map_add d1 x y
theorem d1_sub (x y : Jet τ) : d1 (x - y) = d1 x - d1 y := map_sub d1 x y
theorem d2_sub (x y : Jet τ) : d2 (x - y) = d2 x - d2 y := map_sub d2 x y
theorem d1_smul (c : ℝ) (x : Jet τ) : d1 (c • x) = c • d1 x := map_smul d1 c x
theorem d2_smul (c : ℝ) (x : Jet τ) : d2 (c • x) = c • d2 x := map_smul d2 c x

theorem dir_d1 {x : Jet τ} (hx : IsSmooth x) (e : Shifts) : dir e (d1 x) = d1 (dir e x) :=
  dir_map d1 d1_shift hx e

theorem dir_jmul {x y : Jet τ} (hx : IsSmooth x) (hy : IsSmooth y) (e : Shifts) :
    dir e (jmul τ x y) = jmul τ (dir e x) y + jmul τ x (dir e y) :=
  dir_map₂ (jmul τ) jmul_shift hx hy e

/-- Bounds in `S` for a jet and its first time derivative, and in `S₂` for the second one. -/
structure UptoJ (S S₂ : ℝ → (ℝ → ℝ) → Prop) (P : ℝ) (a : ℝ × ℝ) (k C : ℕ) (f : Jet τ) : Prop where
  smooth : IsSmooth f
  h0 : Upto S P a k C (d0 f)
  h1 : Upto S P a k C (d1 f)
  h2 : Upto S₂ P a k C (d2 f)

theorem Upto.congr {S : ℝ → (ℝ → ℝ) → Prop} {f g : TF τ} (h : f = g) (hf : Upto S P a k C f) :
    Upto S P a k C g := h ▸ hf

namespace UptoJ

theorem congr (h : f = g) (hf : UptoJ S S₂ P a k C f) : UptoJ S S₂ P a k C g := h ▸ hf

theorem mono (hS : IsScale S) (hS₂ : IsScale S₂) (hP : 2 ≤ P) (hf : UptoJ S S₂ P a k C f)
    (hk : k' ≤ k) (hC : C ≤ C') : UptoJ S S₂ P a k' C' f :=
  ⟨hf.smooth, hf.h0.mono hS hP hk hC, hf.h1.mono hS hP hk hC, hf.h2.mono hS₂ hP hk hC⟩

theorem add_same (hS : IsScale S) (hS₂ : IsScale S₂) (hP : 2 ≤ P) (hf : UptoJ S S₂ P a k C f)
    (hg : UptoJ S S₂ P a k C g) : UptoJ S S₂ P a k (C + 1) (f + g) :=
  ⟨hf.smooth.add hg.smooth, by rw [d0_add]; exact hf.h0.add_same hS hP hg.h0,
    by rw [d1_add]; exact hf.h1.add_same hS hP hg.h1,
    by rw [d2_add]; exact hf.h2.add_same hS₂ hP hg.h2⟩

theorem add (hS : IsScale S) (hS₂ : IsScale S₂) (hP : 2 ≤ P) (hf : UptoJ S S₂ P a k C f)
    (hg : UptoJ S S₂ P a k C' g) : UptoJ S S₂ P a k (C + C' + 1) (f + g) :=
  (hf.mono hS hS₂ hP le_rfl (Nat.le_add_right _ _)).add_same hS hS₂ hP
    (hg.mono hS hS₂ hP le_rfl (Nat.le_add_left _ _))

theorem smul (hS : IsScale S) (hS₂ : IsScale S₂) (hP : 2 ≤ P) (hf : UptoJ S S₂ P a k C f) {c : ℝ}
    (hc : |c| ≤ 1) : UptoJ S S₂ P a k C (c • f) :=
  ⟨hf.smooth.smul c, by rw [d0_smul]; exact hf.h0.smul hS hP hc,
    by rw [d1_smul]; exact hf.h1.smul hS hP hc, by rw [d2_smul]; exact hf.h2.smul hS₂ hP hc⟩

theorem sub (hS : IsScale S) (hS₂ : IsScale S₂) (hP : 2 ≤ P) (hf : UptoJ S S₂ P a k C f)
    (hg : UptoJ S S₂ P a k C' g) : UptoJ S S₂ P a k (C + C' + 1) (f - g) := by
  have h := hf.add hS hS₂ hP (hg.smul hS hS₂ hP (c := -1) (by simp))
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

theorem dir_ax (hf : UptoJ S S₂ P a (k + 1) C f) (i : Fin 3) : UptoJ S S₂ P a k C (dir (ax i) f) :=
  ⟨hf.smooth.dir _, by rw [← dir_d0 hf.smooth]; exact hf.h0.dir_ax i,
    by rw [← dir_d1 hf.smooth]; exact hf.h1.dir_ax i,
    by rw [← dir_d2 hf.smooth]; exact hf.h2.dir_ax i⟩

theorem succ_of (hS : IsScale S) (hS₂ : IsScale S₂) (hP : 2 ≤ P) (h0 : UptoJ S S₂ P a 0 C f)
    (h1 : ∀ i, UptoJ S S₂ P a k C' (dir (ax i) f)) : UptoJ S S₂ P a (k + 1) (C + C') f :=
  ⟨h0.smooth,
    h0.h0.succ_of hS hP fun i => by rw [dir_d0 h0.smooth]; exact (h1 i).h0,
    h0.h1.succ_of hS hP fun i => by rw [dir_d1 h0.smooth]; exact (h1 i).h1,
    h0.h2.succ_of hS₂ hP fun i => by rw [dir_d2 h0.smooth]; exact (h1 i).h2⟩

theorem dir_perp (hS : IsScale S) (hS₂ : IsScale S₂) (hP : 2 ≤ P) {n : Fin 2 → ℝ} (h0 : |n 0| ≤ 1)
    (h1 : |n 1| ≤ 1) (hf : UptoJ S S₂ P a (k + 1) C f) :
    UptoJ S S₂ P a k (C + 1) (dir (perp n) f) := by
  rw [Improve.dir_perp]
  exact ((hf.dir_ax 0).smul hS hS₂ hP (by rwa [abs_neg])).add_same hS hS₂ hP
    ((hf.dir_ax 1).smul hS hS₂ hP h0)

/-- The product of a bounded jet and a controlled jet. -/
theorem jmul (hS : IsScale S) (hS₂ : IsScale S₂) (hE : ∀ X b, 0 ≤ X → S X b → S₂ X b) (hP : 2 ≤ P)
    (hf : UptoJ (supS τ) (supS τ) P a k C f) (hg : UptoJ S S₂ P a k C' g) :
    UptoJ S S₂ P a k (C + C' + k + 3) (jmul τ f g) := by
  refine ⟨hf.smooth.jmul hg.smooth, ?_, ?_, ?_⟩
  · rw [d0_jmul]; exact (hf.h0.tmul hS hP hg.h0).mono hS hP le_rfl (by omega)
  · rw [d1_jmul]
    exact ((hf.h1.tmul hS hP hg.h0).add_same hS hP (hf.h0.tmul hS hP hg.h1)).mono hS hP le_rfl
      (by omega)
  · rw [d2_jmul, two_smul]
    have h1 := (hf.h2.tmul hS hP hg.h0).scale hE hP
    have h2 := (hf.h1.tmul hS hP hg.h1).scale hE hP
    have h3 := hf.h0.tmul hS₂ hP hg.h2
    exact ((h1.mono hS₂ hP le_rfl (Nat.le_succ _)).add_same hS₂ hP
      (h2.add_same hS₂ hP h2)).add_same hS₂ hP (h3.mono hS₂ hP le_rfl (by omega))

theorem zmean (hf : UptoJ S S₂ P a k C f) : UptoJ S S₂ P a k C (zmeanJ τ f) :=
  ⟨hf.smooth.map _ zmeanJ_shift, hf.h0.zmean, hf.h1.zmean, hf.h2.zmean⟩

theorem osc (hs : IsSmooth f) (hf : UptoJ S S₂ P a k C (dir (ax 2) f)) :
    UptoJ S S₂ P a k C (f - zmeanJ τ f) :=
  ⟨hs.sub (hs.map _ zmeanJ_shift),
    by rw [d0_sub, d0_zmeanJ]; exact Upto.osc hs.d0 (by rw [dir_d0 hs]; exact hf.h0),
    by rw [d1_sub, d1_zmeanJ]; exact Upto.osc hs.d1 (by rw [dir_d1 hs]; exact hf.h1),
    by rw [d2_sub, d2_zmeanJ]; exact Upto.osc hs.d2 (by rw [dir_d2 hs]; exact hf.h2)⟩

theorem gain {N : ℝ} (hN : 0 < N) (hP : 2 ≤ P)
    (hS : ∀ X b, 0 ≤ X → S X b → S' X fun t => N⁻¹ * b t)
    (hS₂ : ∀ X b, 0 ≤ X → S₂ X b → S₂' X fun t => N⁻¹ * b t) (hf : UptoJ S S₂ P a k C f) :
    UptoJ S' S₂' P a k C (N⁻¹ • f) :=
  ⟨hf.smooth.smul _, by rw [d0_smul]; exact hf.h0.gain hN hP hS,
    by rw [d1_smul]; exact hf.h1.gain hN hP hS, by rw [d2_smul]; exact hf.h2.gain hN hP hS₂⟩

theorem of_norm (hs : IsSmooth f) (h : ∀ w : List (Fin 3), w.length ≤ k → ‖dirs w f‖ ≤ P ^ C) :
    UptoJ (supS τ) (supS τ) P a k C f :=
  ⟨hs,
    Upto.of_norm hs.d0 fun w hw => by
      rw [dirs_map d0 d0_shift hs]; exact (norm_d0_le _).trans (h w hw),
    Upto.of_norm hs.d1 fun w hw => by
      rw [dirs_map d1 d1_shift hs]; exact (norm_d1_le _).trans (h w hw),
    Upto.of_norm hs.d2 fun w hw => by
      rw [dirs_map d2 d2_shift hs]; exact (norm_d2_le _).trans (h w hw)⟩

end UptoJ

/-- The product of a jet with `c + t`, where `c` is a number. -/
noncomputable def aJ (c : ℝ) (t x : Jet τ) : Jet τ := c • x + jmul τ t x

theorem UptoJ.aJ (hS : IsScale S) (hS₂ : IsScale S₂) (hE : ∀ X b, 0 ≤ X → S X b → S₂ X b)
    (hP : 2 ≤ P) {c : ℝ} (hc : |c| ≤ 1) (hf : UptoJ (supS τ) (supS τ) P a k C f)
    (hg : UptoJ S S₂ P a k C' g) : UptoJ S S₂ P a k (C + C' + k + 4) (aJ c f g) :=
  ((hg.smul hS hS₂ hP hc).mono hS hS₂ hP le_rfl (by omega)).add_same hS hS₂ hP
    (hf.jmul hS hS₂ hE hP hg)

end TruthMines.BoussinesqPlaneBlowup.Improve
