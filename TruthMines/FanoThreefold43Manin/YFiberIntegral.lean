module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TruthMines.FanoThreefold43Manin.PeyreConstant
public import TruthMines.FanoThreefold43Manin.MobiusReduction

/-!
# Step 3: `y`-Fiber `SL₂(ℤ)` Lattice-to-Integral Reduction

Replaces `2 * ∑_{e = 1}^{4 ⌊B⌋₊} ∑_{k = 1}^{K_mob B} μ(k) · #(mainCongruenceTriples B e k)` up to
`O(B (log B)² (log log B)²)` by the continuous `y`-area sum over `(x, z, e, k)` with
`(e * k) ∣ sQuad z x`.
-/

open Finset MeasureTheory Set
open scoped Classical ENNReal Pointwise

@[expose] public noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-! ### Subsection 3.1: 1D Convex, Difference-of-Convex & Sign-Chamber Lattice Counting -/

private lemma card_filter_mem_eq {α : Type*} (s : Finset α) (f : α → ℝ) {A B : Set ℝ}
    (h : A = B) [DecidablePred (fun x => f x ∈ A)] [DecidablePred (fun x => f x ∈ B)] :
    (s.filter (fun x => f x ∈ A)).card = (s.filter (fun x => f x ∈ B)).card :=
  congrArg Finset.card (Finset.filter_congr fun _ _ => by rw [h])

private lemma abs_int_card_sub_volume_convex_le_one {R : ℕ} {C : Set ℝ}
    [DecidablePred (fun t : ℤ => (t : ℝ) ∈ C)]
    (hconv : Convex ℝ C) (hsub : C ⊆ Set.Icc (-(R : ℝ)) (R : ℝ)) :
    |(((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ C)).card : ℝ) -
        MeasureTheory.volume.real C| ≤ 1 := by
  let S_int := (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ C)
  have hord : C.OrdConnected := hconv.ordConnected
  have hbdd_lo : BddBelow C := ⟨-(R : ℝ), fun x hx => (hsub hx).1⟩
  have hbdd_hi : BddAbove C := ⟨(R : ℝ), fun x hx => (hsub hx).2⟩
  by_cases hne_int : S_int.Nonempty
  · let m := S_int.min' hne_int
    let M := S_int.max' hne_int
    have hm_mem : m ∈ S_int := Finset.min'_mem S_int hne_int
    have hM_mem : M ∈ S_int := Finset.max'_mem S_int hne_int
    have hm_C : (m : ℝ) ∈ C := (Finset.mem_filter.mp hm_mem).2
    have hM_C : (M : ℝ) ∈ C := (Finset.mem_filter.mp hM_mem).2
    have hm_le_M : m ≤ M := Finset.min'_le S_int M hM_mem
    have hIcc_sub : Set.Icc (m : ℝ) (M : ℝ) ⊆ C := hord.out hm_C hM_C
    have hSint_eq : S_int = Finset.Icc m M := by
      ext t
      constructor
      · intro ht
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le S_int t ht, Finset.le_max' S_int t ht⟩
      · intro ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        have hm_R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
        have hM_R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_R.trans ht1, ht2.trans hM_R⟩, ?_⟩
        exact hIcc_sub ⟨by exact_mod_cast ht1, by exact_mod_cast ht2⟩
    have hcard_eq : (S_int.card : ℝ) = (M : ℝ) - (m : ℝ) + 1 := by
      rw [hSint_eq, Int.card_Icc]
      have hnn : 0 ≤ M + 1 - m := by omega
      have hnat : ((M + 1 - m).toNat : ℤ) = M + 1 - m := Int.toNat_of_nonneg hnn
      have hc : (((M + 1 - m).toNat : ℕ) : ℝ) = (((M + 1 - m).toNat : ℤ) : ℝ) := rfl
      rw [hc, hnat]; push_cast; ring
    have hC_outer : C ⊆ Set.Icc ((m : ℝ) - 1) ((M : ℝ) + 1) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have hx_le : x ≤ ((m - 1 : ℤ) : ℝ) := by push_cast; linarith
        have hm1_le : ((m - 1 : ℤ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
        have hm1_C : ((m - 1 : ℤ) : ℝ) ∈ C :=
          (hord.out hx hm_C) ⟨hx_le, hm1_le⟩
        have hm1_lo : -(R : ℤ) ≤ m - 1 := by
          have : -(R : ℝ) ≤ ((m - 1 : ℤ) : ℝ) := (hsub hm1_C).1
          exact_mod_cast this
        have hm1_hi : m - 1 ≤ (R : ℤ) := by
          have hM_R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
          omega
        have hm1_S : m - 1 ∈ S_int :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1_lo, hm1_hi⟩, hm1_C⟩
        have := Finset.min'_le S_int (m - 1) hm1_S
        omega
      · by_contra hgt
        have hM1_le : (M : ℝ) ≤ ((M + 1 : ℤ) : ℝ) := by push_cast; linarith
        have hle_x : ((M + 1 : ℤ) : ℝ) ≤ x := by push_cast; linarith
        have hM1_C : ((M + 1 : ℤ) : ℝ) ∈ C :=
          (hord.out hM_C hx) ⟨hM1_le, hle_x⟩
        have hM1_hi : M + 1 ≤ (R : ℤ) := by
          have : ((M + 1 : ℤ) : ℝ) ≤ (R : ℝ) := (hsub hM1_C).2
          exact_mod_cast this
        have hM1_lo : -(R : ℤ) ≤ M + 1 := by
          have hm_R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
          omega
        have hM1_S : M + 1 ∈ S_int :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hM1_lo, hM1_hi⟩, hM1_C⟩
        have := Finset.le_max' S_int (M + 1) hM1_S
        omega
    have hfin_outer : volume (Set.Icc ((m : ℝ) - 1) ((M : ℝ) + 1)) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hvol_lo : (M : ℝ) - (m : ℝ) ≤ MeasureTheory.volume.real C := by
      have h1 := MeasureTheory.measureReal_mono hIcc_sub (ne_top_of_le_ne_top hfin_outer
        (MeasureTheory.measure_mono hC_outer))
      rw [Real.volume_real_Icc,
        max_eq_left (by exact_mod_cast Int.sub_nonneg.mpr hm_le_M)] at h1
      exact h1
    have hvol_hi : MeasureTheory.volume.real C ≤ (M : ℝ) - (m : ℝ) + 2 := by
      have h1 := MeasureTheory.measureReal_mono hC_outer hfin_outer
      have hnn : 0 ≤ ((M : ℝ) + 1) - ((m : ℝ) - 1) := by
        have : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm_le_M
        linarith
      rw [Real.volume_real_Icc, max_eq_left hnn] at h1
      linarith
    change |(S_int.card : ℝ) - MeasureTheory.volume.real C| ≤ 1
    rw [hcard_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hemp : S_int = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne_int
    have hcard0 : (S_int.card : ℝ) = 0 := by rw [hemp]; simp
    change |(S_int.card : ℝ) - MeasureTheory.volume.real C| ≤ 1
    rw [hcard0, zero_sub, abs_neg, abs_of_nonneg MeasureTheory.measureReal_nonneg]
    by_cases hC_ne : C.Nonempty
    · let a := sInf C
      let b := sSup C
      have hC_ab : C ⊆ Set.Icc a b := fun x hx => ⟨csInf_le hbdd_lo hx, le_csSup hbdd_hi hx⟩
      have hab_le1 : b - a ≤ 1 := by
        by_contra hgt
        have hex_x : ∃ x ∈ C, b - x > 1 := by
          have h1 : a < b - 1 := by linarith
          obtain ⟨x, hxC, hxl⟩ := exists_lt_of_csInf_lt hC_ne h1
          exact ⟨x, hxC, by linarith⟩
        obtain ⟨x, hxC, hbx⟩ := hex_x
        obtain ⟨y, hyC, hxy1⟩ := exists_lt_of_lt_csSup hC_ne (by linarith : x + 1 < b)
        let n : ℤ := Int.floor x + 1
        have hxn : x ≤ (n : ℝ) := by
          dsimp [n]; push_cast; exact (Int.lt_floor_add_one x).le
        have hny : (n : ℝ) ≤ y := by
          dsimp [n]; push_cast
          have := Int.floor_le x
          linarith
        have hnC : (n : ℝ) ∈ C := (hord.out hxC hyC) ⟨hxn, hny⟩
        have hnR_lo : -(R : ℤ) ≤ n := by
          have : -(R : ℝ) ≤ (n : ℝ) := (hsub hnC).1
          exact_mod_cast this
        have hnR_hi : n ≤ (R : ℤ) := by
          have : (n : ℝ) ≤ (R : ℝ) := (hsub hnC).2
          exact_mod_cast this
        have hnS : n ∈ S_int :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnR_lo, hnR_hi⟩, hnC⟩
        rw [hemp] at hnS; exact Finset.notMem_empty n hnS
      have hfin_ab : volume (Set.Icc a b) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hvol_le : MeasureTheory.volume.real C ≤ MeasureTheory.volume.real (Set.Icc a b) :=
        MeasureTheory.measureReal_mono hC_ab hfin_ab
      obtain ⟨x₀, hx₀⟩ := hC_ne
      have hab_nn : 0 ≤ b - a := by
        have := csInf_le hbdd_lo hx₀
        have := le_csSup hbdd_hi hx₀
        linarith
      rw [Real.volume_real_Icc, max_eq_left hab_nn] at hvol_le
      exact hvol_le.trans hab_le1
    · rw [Set.not_nonempty_iff_eq_empty.mp hC_ne, MeasureTheory.measureReal_empty]
      norm_num

private lemma abs_int_card_sub_volume_convex_sdiff_le_two {R : ℕ} {C U : Set ℝ}
    [DecidablePred (fun t : ℤ => (t : ℝ) ∈ C \ U)]
    (hC_conv : Convex ℝ C) (hU_conv : Convex ℝ U)
    (hC_meas : MeasurableSet C) (hU_meas : MeasurableSet U)
    (hsub : C ⊆ Set.Icc (-(R : ℝ)) (R : ℝ)) :
    |(((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ C \ U)).card : ℝ) -
        MeasureTheory.volume.real (C \ U)| ≤ 2 := by
  let U' := C ∩ U
  have hU'_conv : Convex ℝ U' := hC_conv.inter hU_conv
  have hsdiff_eq : C \ U = C \ U' := by ext x; simp [U']
  rw [card_filter_mem_eq _ _ hsdiff_eq, hsdiff_eq]
  by_cases hne : U'.Nonempty
  · have hbdd_lo : BddBelow U' := ⟨-(R : ℝ), fun x hx => (hsub hx.1).1⟩
    have hbdd_hi : BddAbove U' := ⟨(R : ℝ), fun x hx => (hsub hx.1).2⟩
    let a := sInf U'
    let b := sSup U'
    let C_L := { x ∈ C \ U' | x ≤ a }
    let C_R := { x ∈ C \ U' | b ≤ x }
    have hordU : U'.OrdConnected := hU'_conv.ordConnected
    have hIoo_U' : Set.Ioo a b ⊆ U' := by
      intro x ⟨hax, hxb⟩
      obtain ⟨u, huU, hux⟩ := exists_lt_of_csInf_lt hne hax
      obtain ⟨v, hvU, hxv⟩ := exists_lt_of_lt_csSup hne hxb
      exact (hordU.out huU hvU) ⟨hux.le, hxv.le⟩
    have hunion : C \ U' = C_L ∪ C_R := by
      ext x
      constructor
      · intro hx
        by_cases hxa : x ≤ a
        · exact Or.inl ⟨hx, hxa⟩
        · by_cases hbx : b ≤ x
          · exact Or.inr ⟨hx, hbx⟩
          · exact False.elim (hx.2 (hIoo_U' ⟨lt_of_not_ge hxa, lt_of_not_ge hbx⟩))
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint C_L C_R := by
      rw [Set.disjoint_left]
      intro x ⟨hx_sd, hxa⟩ ⟨_, hbx⟩
      obtain ⟨u₀, hu₀⟩ := hne
      have ha_le_u : a ≤ u₀ := csInf_le hbdd_lo hu₀
      have hu_le_b : u₀ ≤ b := le_csSup hbdd_hi hu₀
      have hxu : x = u₀ := by linarith
      exact hx_sd.2 (hxu ▸ hu₀)
    have hCL_conv : Convex ℝ C_L := by
      rw [convex_iff_ordConnected]
      refine ⟨fun {x} hx {y} hy z hzy => ⟨⟨(hC_conv.ordConnected.out hx.1.1 hy.1.1) hzy, ?_⟩,
        hzy.2.trans hy.2⟩⟩
      intro hzU
      have ha_le_z : a ≤ z := csInf_le hbdd_lo hzU
      have hzy_eq : y = z := le_antisymm (hy.2.trans ha_le_z) hzy.2
      exact hy.1.2 (hzy_eq ▸ hzU)
    have hCR_conv : Convex ℝ C_R := by
      rw [convex_iff_ordConnected]
      refine ⟨fun {x} hx {y} hy z hzy => ⟨⟨(hC_conv.ordConnected.out hx.1.1 hy.1.1) hzy, ?_⟩,
        hx.2.trans hzy.1⟩⟩
      intro hzU
      have hz_le_b : z ≤ b := le_csSup hbdd_hi hzU
      have hxz_eq : x = z := le_antisymm hzy.1 (hz_le_b.trans hx.2)
      exact hx.1.2 (hxz_eq ▸ hzU)
    have hU'_meas : MeasurableSet U' := hC_meas.inter hU_meas
    have hCR_meas : MeasurableSet C_R := (hC_meas.diff hU'_meas).inter measurableSet_Ici
    have hfin_R : volume (Set.Icc (-(R : ℝ)) (R : ℝ)) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hCR_sub : C_R ⊆ Set.Icc (-(R : ℝ)) (R : ℝ) := fun x hx => hsub hx.1.1
    have hCL_sub : C_L ⊆ Set.Icc (-(R : ℝ)) (R : ℝ) := fun x hx => hsub hx.1.1
    have hvol_union :
        MeasureTheory.volume.real (C_L ∪ C_R) =
          MeasureTheory.volume.real C_L + MeasureTheory.volume.real C_R :=
      MeasureTheory.measureReal_union hdisj hCR_meas
        (ne_top_of_le_ne_top hfin_R (MeasureTheory.measure_mono hCL_sub))
        (ne_top_of_le_ne_top hfin_R (MeasureTheory.measure_mono hCR_sub))
    let F_L := (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ C_L)
    let F_R := (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ C_R)
    have hfilt_union :
        (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ C_L ∪ C_R) = F_L ∪ F_R := by
      ext t; simp only [F_L, F_R, Finset.mem_union, Finset.mem_filter, Set.mem_union]; tauto
    have hfilt_disj : Disjoint F_L F_R := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      exact Set.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hcard_union :
        (((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ C_L ∪ C_R)).card : ℝ) =
          (F_L.card : ℝ) + (F_R.card : ℝ) := by
      rw [hfilt_union, Finset.card_union_of_disjoint hfilt_disj, Nat.cast_add]
    have hvol_sdiff : MeasureTheory.volume.real (C \ U') =
        MeasureTheory.volume.real (C_L ∪ C_R) :=
      congrArg (fun S => MeasureTheory.volume.real S) hunion
    rw [card_filter_mem_eq _ _ hunion, hcard_union, hvol_sdiff, hvol_union]
    have b1 : |(F_L.card : ℝ) - MeasureTheory.volume.real C_L| ≤ 1 :=
      abs_int_card_sub_volume_convex_le_one hCL_conv hCL_sub
    have b2 : |(F_R.card : ℝ) - MeasureTheory.volume.real C_R| ≤ 1 :=
      abs_int_card_sub_volume_convex_le_one hCR_conv hCR_sub
    calc |((F_L.card : ℝ) + (F_R.card : ℝ)) -
            (MeasureTheory.volume.real C_L + MeasureTheory.volume.real C_R)|
        = |((F_L.card : ℝ) - MeasureTheory.volume.real C_L) +
            ((F_R.card : ℝ) - MeasureTheory.volume.real C_R)| :=
          congrArg abs (add_sub_add_comm _ _ _ _)
      _ ≤ |(F_L.card : ℝ) - MeasureTheory.volume.real C_L| +
            |(F_R.card : ℝ) - MeasureTheory.volume.real C_R| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add b1 b2
      _ = 2 := by norm_num
  · have hemp : U' = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hsd : C \ U' = C := by rw [hemp, Set.sdiff_empty]
    rw [card_filter_mem_eq _ _ hsd, hsd]
    exact (abs_int_card_sub_volume_convex_le_one hC_conv hsub).trans (by norm_num : (1 : ℝ) ≤ 2)

private lemma abs_int_card_sub_volume_quad_sublevel_le_two {R : ℕ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_meas : MeasurableSet I)
    (hsub : I ⊆ Set.Icc (-(R : ℝ)) (R : ℝ)) (a b c : ℝ)
    [DecidablePred (fun t : ℤ => (t : ℝ) ∈ { t ∈ I | a * t ^ 2 + b * t + c ≤ 0 })] :
    |(((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
        (fun t : ℤ => (t : ℝ) ∈ { t ∈ I | a * t ^ 2 + b * t + c ≤ 0 })).card : ℝ) -
      MeasureTheory.volume.real { t ∈ I | a * t ^ 2 + b * t + c ≤ 0 }| ≤ 2 := by
  let S := { t ∈ I | a * t ^ 2 + b * t + c ≤ 0 }
  rcases le_or_gt 0 a with ha | ha
  · have hS_conv : Convex ℝ S := by
      intro x hx y hy u v hu hv huv
      refine ⟨hI_conv hx.1 hy.1 hu hv huv, ?_⟩
      show a * (u * x + v * y) ^ 2 + b * (u * x + v * y) + c ≤ 0
      have hv_eq : v = 1 - u := by linarith
      have hid :
          u * (a * x ^ 2 + b * x + c) + v * (a * y ^ 2 + b * y + c) -
            (a * (u * x + v * y) ^ 2 + b * (u * x + v * y) + c) =
          a * u * v * (x - y) ^ 2 := by
        rw [hv_eq]; ring
      have hnn : 0 ≤ a * u * v * (x - y) ^ 2 := by positivity
      have hcomb : u * (a * x ^ 2 + b * x + c) + v * (a * y ^ 2 + b * y + c) ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx.2)
          (mul_nonpos_of_nonneg_of_nonpos hv hy.2)
      linarith
    exact (abs_int_card_sub_volume_convex_le_one hS_conv (fun x hx => hsub hx.1)).trans
      (by norm_num : (1 : ℝ) ≤ 2)
  · let U : Set ℝ := { t : ℝ | (-a) * t ^ 2 + (-b) * t + (-c) < 0 }
    have hU_conv : Convex ℝ U := by
      intro x hx y hy u v hu hv huv
      show (-a) * (u * x + v * y) ^ 2 + (-b) * (u * x + v * y) + (-c) < 0
      have hx' : (-a) * x ^ 2 + (-b) * x + (-c) < 0 := hx
      have hy' : (-a) * y ^ 2 + (-b) * y + (-c) < 0 := hy
      have hv_eq : v = 1 - u := by linarith
      have hid :
          u * ((-a) * x ^ 2 + (-b) * x + (-c)) + v * ((-a) * y ^ 2 + (-b) * y + (-c)) -
            ((-a) * (u * x + v * y) ^ 2 + (-b) * (u * x + v * y) + (-c)) =
          (-a) * u * v * (x - y) ^ 2 := by
        rw [hv_eq]; ring
      have hnn : 0 ≤ (-a) * u * v * (x - y) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hu) hv) (sq_nonneg _)
      have hlt_comb :
          u * ((-a) * x ^ 2 + (-b) * x + (-c)) + v * ((-a) * y ^ 2 + (-b) * y + (-c)) < 0 := by
        rcases eq_or_lt_of_le hu with rfl | hu_pos
        · rw [hv_eq]; linarith
        · exact add_lt_of_lt_of_nonpos (mul_neg_of_pos_of_neg hu_pos hx')
            (mul_nonpos_of_nonneg_of_nonpos hv (le_of_lt hy'))
      linarith
    have hU_meas : MeasurableSet U :=
      isOpen_lt (by fun_prop) continuous_const |>.measurableSet
    have hS_eq : S = I \ U := by
      ext t
      change (t ∈ I ∧ a * t ^ 2 + b * t + c ≤ 0) ↔
        (t ∈ I ∧ ¬ ((-a) * t ^ 2 + (-b) * t + (-c) < 0))
      exact ⟨fun ⟨ht, hle⟩ => ⟨ht, by linarith⟩, fun ⟨ht, hge⟩ => ⟨ht, by linarith⟩⟩
    change |(((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ S)).card : ℝ) -
        MeasureTheory.volume.real S| ≤ 2
    rw [card_filter_mem_eq _ _ hS_eq, hS_eq]
    exact abs_int_card_sub_volume_convex_sdiff_le_two hI_conv hU_conv hI_meas hU_meas hsub

private lemma convex_affine_ge (α β c : ℝ) : Convex ℝ { t : ℝ | c ≤ α * t + β } := by
  intro x hx y hy u v hu hv huv
  show c ≤ α * (u * x + v * y) + β
  have hx' : c ≤ α * x + β := hx
  have hy' : c ≤ α * y + β := hy
  calc c = (u + v) * c := by rw [huv, one_mul]
    _ = u * c + v * c := add_mul u v c
    _ ≤ u * (α * x + β) + v * (α * y + β) :=
        add_le_add (mul_le_mul_of_nonneg_left hx' hu) (mul_le_mul_of_nonneg_left hy' hv)
    _ = α * (u * x + v * y) + (u + v) * β := by ring
    _ = α * (u * x + v * y) + β := by rw [huv, one_mul]

private lemma convex_affine_gt (α β c : ℝ) : Convex ℝ { t : ℝ | c < α * t + β } := by
  intro x hx y hy u v hu hv huv
  show c < α * (u * x + v * y) + β
  have hx' : c < α * x + β := hx
  have hy' : c < α * y + β := hy
  have hlt : u * c + v * c < u * (α * x + β) + v * (α * y + β) := by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      rw [hv1]; linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' hu_pos)
        (mul_le_mul_of_nonneg_left hy'.le hv)
  calc c = (u + v) * c := by rw [huv, one_mul]
    _ = u * c + v * c := add_mul u v c
    _ < u * (α * x + β) + v * (α * y + β) := hlt
    _ = α * (u * x + v * y) + (u + v) * β := by ring
    _ = α * (u * x + v * y) + β := by rw [huv, one_mul]

private def sgnBool (s : Bool) : ℝ :=
  if s then 1 else -1

private def halfSignSet (s : Bool) (α β : ℝ) : Set ℝ :=
  if s then { t : ℝ | 0 ≤ α * t + β } else { t : ℝ | α * t + β < 0 }

private lemma convex_halfSignSet (s : Bool) (α β : ℝ) : Convex ℝ (halfSignSet s α β) := by
  unfold halfSignSet
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have heq : { t : ℝ | α * t + β < 0 } = { t : ℝ | 0 < (-α) * t + (-β) } := by
      ext t; change α * t + β < 0 ↔ 0 < (-α) * t + (-β)
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    rw [heq]; exact convex_affine_gt (-α) (-β) 0
  · simp only [↓reduceIte]; exact convex_affine_ge α β 0

private lemma measurableSet_halfSignSet (s : Bool) (α β : ℝ) :
    MeasurableSet (halfSignSet s α β) := by
  unfold halfSignSet
  cases s
  · exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  · exact (isClosed_le continuous_const (by fun_prop)).measurableSet

private lemma abs_eq_on_halfSignSet (s : Bool) (α β t : ℝ) (ht : t ∈ halfSignSet s α β) :
    |α * t + β| = sgnBool s * (α * t + β) := by
  unfold halfSignSet at ht
  unfold sgnBool
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
    change α * t + β < 0 at ht
    rw [abs_of_neg ht]; ring
  · simp only [↓reduceIte] at ht ⊢
    change 0 ≤ α * t + β at ht
    rw [abs_of_nonneg ht]; ring

private def signChamber (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (idx : Bool × Bool × Bool × Bool) : Set ℝ :=
  halfSignSet idx.1 a₁ b₁ ∩
  halfSignSet idx.2.1 a₂ b₂ ∩
  halfSignSet idx.2.2.1 (sgnBool idx.1 * a₁ - sgnBool idx.2.1 * a₂)
    (sgnBool idx.1 * b₁ - sgnBool idx.2.1 * b₂) ∩
  halfSignSet idx.2.2.2 a₃ b₃

private def tauSliceSet (a₁ b₁ a₂ b₂ a₃ b₃ R_lo U_abs H₁ H₂ : ℝ) : Set ℝ :=
  { t : ℝ |
    R_lo < max |a₁ * t + b₁| |a₂ * t + b₂| ∧
    max |a₁ * t + b₁| |a₂ * t + b₂| * U_abs ≤ H₁ ∧
    max |a₁ * t + b₁| |a₂ * t + b₂| * |a₃ * t + b₃| ≤ H₂ }

private lemma abs_int_card_sub_volume_tauSlice_le {R : ℕ}
    (a₁ b₁ a₂ b₂ a₃ b₃ R_lo U_abs H₁ H₂ : ℝ)
    [DecidablePred (fun t : ℤ => (t : ℝ) ∈ tauSliceSet a₁ b₁ a₂ b₂ a₃ b₃ R_lo U_abs H₁ H₂)]
    (hsub : tauSliceSet a₁ b₁ a₂ b₂ a₃ b₃ R_lo U_abs H₁ H₂ ⊆ Set.Icc (-(R : ℝ)) (R : ℝ)) :
    |(((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
        (fun t : ℤ => (t : ℝ) ∈ tauSliceSet a₁ b₁ a₂ b₂ a₃ b₃ R_lo U_abs H₁ H₂)).card : ℝ) -
      MeasureTheory.volume.real (tauSliceSet a₁ b₁ a₂ b₂ a₃ b₃ R_lo U_abs H₁ H₂)| ≤ 32 := by
  let Ω := tauSliceSet a₁ b₁ a₂ b₂ a₃ b₃ R_lo U_abs H₁ H₂
  let Ch := signChamber a₁ b₁ a₂ b₂ a₃ b₃
  have hCh_disj : ∀ i j : Bool × Bool × Bool × Bool, i ≠ j → Disjoint (Ch i) (Ch j) := by
    intro ⟨i₁, i₂, i₃, i₄⟩ ⟨j₁, j₂, j₃, j₄⟩ hne
    rw [Set.disjoint_left]
    intro t hti htj
    have h1 : ∀ (b₁' b₂' : Bool) α β,
        t ∈ halfSignSet b₁' α β → t ∈ halfSignSet b₂' α β → b₁' = b₂' := by
      intro b₁' b₂' α β hA hB
      unfold halfSignSet at hA hB
      cases b₁' <;> cases b₂'
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hA hB
        change α * t + β < 0 at hA; change 0 ≤ α * t + β at hB; exfalso; linarith
      · simp only [Bool.false_eq_true, ↓reduceIte] at hA hB
        change 0 ≤ α * t + β at hA; change α * t + β < 0 at hB; exfalso; linarith
      · rfl
    have e1 : i₁ = j₁ := h1 i₁ j₁ a₁ b₁ hti.1.1.1 htj.1.1.1
    have e2 : i₂ = j₂ := h1 i₂ j₂ a₂ b₂ hti.1.1.2 htj.1.1.2
    subst e1; subst e2
    have e3 : i₃ = j₃ := h1 i₃ j₃ _ _ hti.1.2 htj.1.2
    have e4 : i₄ = j₄ := h1 i₄ j₄ a₃ b₃ hti.2 htj.2
    subst e3; subst e4
    exact hne rfl
  have hCh_cover : ∀ t : ℝ, ∃ idx : Bool × Bool × Bool × Bool, t ∈ Ch idx := by
    intro t
    let b1 : Bool := decide (0 ≤ a₁ * t + b₁)
    let b2 : Bool := decide (0 ≤ a₂ * t + b₂)
    let b3 : Bool := decide
      (0 ≤ (sgnBool b1 * a₁ - sgnBool b2 * a₂) * t + (sgnBool b1 * b₁ - sgnBool b2 * b₂))
    let b4 : Bool := decide (0 ≤ a₃ * t + b₃)
    have hm : ∀ α β : ℝ, t ∈ halfSignSet (decide (0 ≤ α * t + β)) α β := by
      intro α β; unfold halfSignSet
      by_cases h : 0 ≤ α * t + β
      · simp only [decide_eq_true h, ↓reduceIte]; exact h
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; exact lt_of_not_ge h
    exact ⟨(b1, b2, b3, b4), ⟨⟨⟨hm _ _, hm _ _⟩, hm _ _⟩, hm _ _⟩⟩
  let Piece (idx : Bool × Bool × Bool × Bool) : Set ℝ := Ω ∩ Ch idx
  let U_univ : Finset (Bool × Bool × Bool × Bool) := Finset.univ
  have hΩ_union : Ω = ⋃ idx ∈ U_univ, Piece idx := by
    ext t
    constructor
    · intro ht
      obtain ⟨idx, hidx⟩ := hCh_cover t
      exact Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_univ idx, ⟨ht, hidx⟩⟩
    · intro ht
      obtain ⟨idx, _, hP⟩ := Set.mem_iUnion₂.mp ht
      exact hP.1
  have hPiece_meas : ∀ idx, MeasurableSet (Piece idx) := by
    intro idx
    have hΩ_meas : MeasurableSet Ω := by
      dsimp [Ω, tauSliceSet]
      have c1 : Continuous fun t : ℝ => max |a₁ * t + b₁| |a₂ * t + b₂| := by fun_prop
      have c2 : Continuous fun t : ℝ => (max |a₁ * t + b₁| |a₂ * t + b₂|) * U_abs := by fun_prop
      have c3 : Continuous fun t : ℝ =>
          (max |a₁ * t + b₁| |a₂ * t + b₂|) * |a₃ * t + b₃| := by fun_prop
      exact (isOpen_lt continuous_const c1).measurableSet.inter
        ((isClosed_le c2 continuous_const).measurableSet.inter
          (isClosed_le c3 continuous_const).measurableSet)
    exact hΩ_meas.inter
      (((measurableSet_halfSignSet idx.1 _ _).inter (measurableSet_halfSignSet idx.2.1 _ _)).inter
        (measurableSet_halfSignSet idx.2.2.1 _ _) |>.inter (measurableSet_halfSignSet idx.2.2.2 _ _))
  have hfin_R : volume (Set.Icc (-(R : ℝ)) (R : ℝ)) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hvol_sum :
      MeasureTheory.volume.real Ω =
        ∑ idx ∈ U_univ, MeasureTheory.volume.real (Piece idx) := by
    have hvol_enn :
        volume Ω = ∑ idx ∈ U_univ, volume (Piece idx) := by
      rw [hΩ_union]
      exact MeasureTheory.measure_biUnion_finset
        (fun i _ j _ hij => (hCh_disj i j hij).mono Set.inter_subset_right Set.inter_subset_right)
        (fun i _ => hPiece_meas i)
    rw [MeasureTheory.measureReal_def, hvol_enn,
      ENNReal.toReal_sum (fun i _ => ne_top_of_le_ne_top hfin_R
        (MeasureTheory.measure_mono (fun t ht => hsub ht.1)))]
    rfl
  have hcard_sum :
      (((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ Ω)).card : ℝ) =
        ∑ idx ∈ U_univ,
          (((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ Piece idx)).card : ℝ) := by
    have hbiU :
        (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ Ω) =
          U_univ.biUnion
            (fun idx => (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ Piece idx)) := by
      ext t
      simp only [U_univ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hB, hO⟩ => let ⟨idx, hC⟩ := hCh_cover (t : ℝ); ⟨idx, hB, hO, hC⟩,
        fun ⟨_, hB, hP⟩ => ⟨hB, hP.1⟩⟩
    rw [hbiU, Finset.card_biUnion, Nat.cast_sum]
    intro i _ j _ hij
    change Disjoint
      ((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ Piece i))
      ((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ Piece j))
    rw [Finset.disjoint_left]
    intro t h1 h2
    exact Set.disjoint_left.mp (hCh_disj i j hij)
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hpt_bound : ∀ idx ∈ U_univ,
      |(((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ Piece idx)).card : ℝ) -
          MeasureTheory.volume.real (Piece idx)| ≤ 2 := by
    rintro ⟨i₁, i₂, i₃, i₄⟩ _
    let α := if i₃ then sgnBool i₁ * a₁ else sgnBool i₂ * a₂
    let β := if i₃ then sgnBool i₁ * b₁ else sgnBool i₂ * b₂
    let γ := sgnBool i₄ * a₃
    let δ := sgnBool i₄ * b₃
    let I_lin : Set ℝ :=
      Ch (i₁, i₂, i₃, i₄) ∩ { t : ℝ | R_lo < α * t + β } ∩
        { t : ℝ | (α * t + β) * U_abs ≤ H₁ }
    have hI_conv : Convex ℝ I_lin := by
      have hCh_c : Convex ℝ (Ch (i₁, i₂, i₃, i₄)) :=
        (((convex_halfSignSet i₁ _ _).inter (convex_halfSignSet i₂ _ _)).inter
          (convex_halfSignSet i₃ _ _)).inter (convex_halfSignSet i₄ _ _)
      have h1 : Convex ℝ { t : ℝ | R_lo < α * t + β } := convex_affine_gt α β R_lo
      have h2 : Convex ℝ { t : ℝ | (α * t + β) * U_abs ≤ H₁ } := by
        have : { t : ℝ | (α * t + β) * U_abs ≤ H₁ } =
            { t : ℝ | -H₁ ≤ (-α * U_abs) * t + (-β * U_abs) } := by
          ext t
          change (α * t + β) * U_abs ≤ H₁ ↔ -H₁ ≤ (-α * U_abs) * t + (-β * U_abs)
          exact ⟨fun h => by linarith, fun h => by linarith⟩
        rw [this]; exact convex_affine_ge _ _ _
      exact (hCh_c.inter h1).inter h2
    have hI_meas : MeasurableSet I_lin := by
      have hCh_m : MeasurableSet (Ch (i₁, i₂, i₃, i₄)) :=
        (((measurableSet_halfSignSet i₁ _ _).inter (measurableSet_halfSignSet i₂ _ _)).inter
          (measurableSet_halfSignSet i₃ _ _)).inter (measurableSet_halfSignSet i₄ _ _)
      exact (hCh_m.inter (isOpen_lt continuous_const (by fun_prop)).measurableSet).inter
        (isClosed_le (by fun_prop) continuous_const).measurableSet
    have hmax_on_Ch : ∀ t ∈ Ch (i₁, i₂, i₃, i₄),
        max |a₁ * t + b₁| |a₂ * t + b₂| = α * t + β ∧ |a₃ * t + b₃| = γ * t + δ := by
      intro t ht
      have ha1 := abs_eq_on_halfSignSet i₁ a₁ b₁ t ht.1.1.1
      have ha2 := abs_eq_on_halfSignSet i₂ a₂ b₂ t ht.1.1.2
      have ha3 := abs_eq_on_halfSignSet i₄ a₃ b₃ t ht.2
      refine ⟨?_, by rw [ha3]; dsimp [γ, δ]; ring⟩
      rw [ha1, ha2]
      have h3 := ht.1.2
      dsimp [Ch, signChamber] at h3
      dsimp [α, β]
      unfold halfSignSet at h3
      cases i₃
      · simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢
        change (sgnBool i₁ * a₁ - sgnBool i₂ * a₂) * t +
          (sgnBool i₁ * b₁ - sgnBool i₂ * b₂) < 0 at h3
        rw [max_eq_right (by linarith)]; ring
      · simp only [↓reduceIte] at h3 ⊢
        change 0 ≤ (sgnBool i₁ * a₁ - sgnBool i₂ * a₂) * t +
          (sgnBool i₁ * b₁ - sgnBool i₂ * b₂) at h3
        rw [max_eq_left (by linarith)]; ring
    let I_lin' := I_lin ∩ Set.Icc (-(R : ℝ)) (R : ℝ)
    have hPiece_eq' :
        Piece (i₁, i₂, i₃, i₄) = { t ∈ I_lin' |
          (α * γ) * t ^ 2 + (α * δ + β * γ) * t + (β * δ - H₂) ≤ 0 } := by
      ext t
      constructor
      · rintro ⟨⟨hR, hH1, hH2⟩, hC⟩
        have htsub : t ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := hsub ⟨hR, hH1, hH2⟩
        obtain ⟨hm_eq, h3_eq⟩ := hmax_on_Ch t hC
        rw [hm_eq] at hR hH1 hH2
        rw [h3_eq] at hH2
        exact ⟨⟨⟨⟨hC, hR⟩, hH1⟩, htsub⟩, by
          linarith [show (α * t + β) * (γ * t + δ) - H₂ =
            (α * γ) * t ^ 2 + (α * δ + β * γ) * t + (β * δ - H₂) by ring]⟩
      · rintro ⟨⟨⟨⟨hC, hR⟩, hH1⟩, _⟩, hQ⟩
        obtain ⟨hm_eq, h3_eq⟩ := hmax_on_Ch t hC
        refine ⟨⟨?_, ?_, ?_⟩, hC⟩
        · rwa [hm_eq]
        · rwa [hm_eq]
        · rw [hm_eq, h3_eq]; linarith [show (α * t + β) * (γ * t + δ) - H₂ =
            (α * γ) * t ^ 2 + (α * δ + β * γ) * t + (β * δ - H₂) by ring]
    rw [card_filter_mem_eq _ _ hPiece_eq', hPiece_eq']
    exact abs_int_card_sub_volume_quad_sublevel_le_two
      (hI_conv.inter (convex_Icc _ _)) (hI_meas.inter measurableSet_Icc)
      Set.inter_subset_right _ _ _
  change |(((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun t : ℤ => (t : ℝ) ∈ Ω)).card : ℝ) -
      MeasureTheory.volume.real Ω| ≤ 32
  rw [hcard_sum, hvol_sum, ← Finset.sum_sub_distrib]
  have hcard16 : U_univ.card = 16 := by
    dsimp [U_univ]
    simp [Fintype.card_prod]
  calc |(∑ idx ∈ U_univ,
          ((((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
              (fun t : ℤ => (t : ℝ) ∈ Piece idx)).card : ℝ) -
            MeasureTheory.volume.real (Piece idx)))|
      ≤ ∑ idx ∈ U_univ,
          |(((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
              (fun t : ℤ => (t : ℝ) ∈ Piece idx)).card : ℝ) -
            MeasureTheory.volume.real (Piece idx)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _idx ∈ U_univ, (2 : ℝ) := Finset.sum_le_sum hpt_bound
    _ = 32 := by rw [Finset.sum_const, hcard16]; norm_num

/-! ### Subsection 3.2: Continuous `y`-Area Definitions, `{y, -y}` Pairing & Range Trim -/

/-- `y`-primitivity Möbius truncation cutoff `⌊(log B)¹⁶⌋₊`. -/
def L_y (B : ℝ) : ℕ :=
  Nat.floor ((Real.log B) ^ 16)

/-- Real `ℓ_∞` norm `max |η₁| |η₂|` on `ℝ × ℝ`. -/
def realNorm2 (η : ℝ × ℝ) : ℝ :=
  max |η.1| |η.2|

/-- Real linear skew-form `F₁(x, η) = x₁ η₂ - x₂ η₁`. -/
def F1Real (x : ℤ × ℤ) (η : ℝ × ℝ) : ℝ :=
  (x.1 : ℝ) * η.2 - (x.2 : ℝ) * η.1

/-- Real trilinear form `F₂(x, η, z) = x₁ η₁ z₂ - x₂ η₂ z₁`. -/
def F2Real (x z : ℤ × ℤ) (η : ℝ × ℝ) : ℝ :=
  (x.1 : ℝ) * η.1 * (z.2 : ℝ) - (x.2 : ℝ) * η.2 * (z.1 : ℝ)

/-- Parameterized continuous shaved `y`-fiber region with norm threshold `R_y` (`R_y < ‖η‖_∞`),
determinant threshold `R_f` (`R_f < |F₁(x, η)|`), and height threshold `H`. -/
def paramYSet (R_y R_f H : ℝ) (e : ℕ) (x z : ℤ × ℤ) : Set (ℝ × ℝ) :=
  { η : ℝ × ℝ |
    R_y < realNorm2 η ∧
    R_f < |F1Real x η| ∧
    (MaxNorm2 x : ℝ) * realNorm2 η * (MaxNorm2 z : ℝ) *
      max (|F1Real x η| * (MaxNorm2 z : ℝ)) |F2Real x z η| ≤ (e : ℝ) * H }

/-- Shaved continuous `y`-fiber region (`η ∈ ℝ × ℝ`, both signs included) matching the discrete
shaving thresholds `K_diag B * ‖x‖_∞ < ‖η‖_∞`, `K_w B * e < |F₁(x, η)|`, and height `≤ e H`. -/
def shavedYSet (B H : ℝ) (e : ℕ) (x z : ℤ × ℤ) : Set (ℝ × ℝ) :=
  paramYSet ((K_diag B : ℝ) * (MaxNorm2 x : ℝ)) ((K_w B : ℝ) * (e : ℝ)) H e x z

/-- 2D Lebesgue area of `shavedYSet B H e x z`. -/
def shavedYArea (B H : ℝ) (e : ℕ) (x z : ℤ × ℤ) : ℝ :=
  MeasureTheory.volume.real (shavedYSet B H e x z)

/-- Individual `ℓ`-term `μ(ℓ) gcd(m, ℓ) / ℓ²` (`0` at `ℓ = 0`) of the `y`-primitivity sieve. -/
def ySieveSeriesTerm (m ℓ : ℕ) : ℝ :=
  if ℓ = 0 then 0
  else (ArithmeticFunction.moebius ℓ : ℝ) * (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)

/-- Truncated `y`-primitivity arithmetic density `(1 / m) * ∑_{ℓ = 1}^{L_y B} μ(ℓ) gcd(m, ℓ) / ℓ²`. -/
def ySieveTruncFactor (B : ℝ) (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 (L_y B), ySieveSeriesTerm m ℓ

/-- Convergent `y`-primitivity arithmetic density
`(1 / m) * ∑'_{ℓ ≥ 1} μ(ℓ) gcd(m, ℓ) / ℓ² = (1 / m) * (6 / π²) * ∏_{p ∣ m} (p / (p + 1))`. -/
def ySieveFactor (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑' ℓ : ℕ, ySieveSeriesTerm m ℓ

/-- Shaved canonical `(x, z)` base finset at congruence modulus `m`:
`IsCanon2 x`, `IsCanon2 z`, `¬ IsSquare (z₁ z₂)`, `Z_cut B < ‖z‖_∞`, `X_cut B < ‖x‖_∞`,
and `m ∣ sQuad z x`. -/
def shavedXZPairs (B : ℝ) (m : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let N := Nat.floor B
  ((intBox2 N) ×ˢ (intBox2 N)).filter fun xz =>
    IsCanon2 xz.1 ∧ IsCanon2 xz.2 ∧ ¬ IsSquare (xz.2.1 * xz.2.2) ∧
    Z_cut B < MaxNorm2 xz.2 ∧ X_cut B < MaxNorm2 xz.1 ∧
    (m : ℤ) ∣ sQuad xz.2 xz.1

/-- Full-sign shaved `y` sublattice finset (without `IsCanon2 y` or `gcd = 1`) at height `B`,
scale `e`, and `F₁`-modulus `m`. -/
private def shavedYSublatticeFinset (B : ℝ) (e m : ℕ) (x z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (intBox2 (Nat.floor B)).filter fun y =>
    K_diag B * MaxNorm2 x < MaxNorm2 y ∧
    K_w B * e < (F1Int x y).natAbs ∧
    chartHeightNumer x y z ≤ e * Nat.floor B ∧
    (m : ℤ) ∣ F1Int x y

/-- Full-sign primitive shaved `y` finset (`Int.gcd y₁ y₂ = 1`, both signs included). -/
private def shavedYPrimFinset (B : ℝ) (e m : ℕ) (x z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (shavedYSublatticeFinset B e m x z).filter fun y => Int.gcd y.1 y.2 = 1

private lemma K_w_ge_one_local {B : ℝ} (hB : Real.exp 32 ≤ B) : 1 ≤ K_w B := by
  unfold K_w
  refine Nat.floor_pos.mpr ?_
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log B)

private lemma K_diag_ge_one_local {B : ℝ} (hB : Real.exp 32 ≤ B) : 1 ≤ K_diag B := by
  unfold K_diag
  refine Nat.floor_pos.mpr ?_
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log B)

private lemma Z_cut_ge_two_local {B : ℝ} (hB : Real.exp 32 ≤ B) : 2 ≤ Z_cut B := by
  unfold Z_cut
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have h1 : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
  exact Nat.le_floor (by push_cast; linarith)

/-- For `B ≥ exp 32`, `e > ⌊B⌋₊`, and `k ≥ 1`, `mainCongruenceTriples B e k` is empty. -/
private lemma mainCongruenceTriples_eq_empty_of_gt_floor {B : ℝ} (hB : Real.exp 32 ≤ B)
    {e k : ℕ} (he : Nat.floor B < e) (hk : 1 ≤ k) :
    mainCongruenceTriples B e k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨ht_op, hZ_gt, _, hY_gt, hF1_gt, hnum_le, hek_dvd⟩ := Finset.mem_filter.mp ht
  obtain ⟨⟨hx, hy, _, _, hnsq⟩, _⟩ := mem_openTriplesFinset_iff.mp ht_op
  have hKw1 : 1 ≤ K_w B := K_w_ge_one_local hB
  have hKd1 : 1 ≤ K_diag B := K_diag_ge_one_local hB
  have hZ2 : 2 ≤ MaxNorm2 t.2.2 := (Z_cut_ge_two_local hB).trans hZ_gt.le
  have hX1 : 1 ≤ MaxNorm2 t.1 := hx.maxNorm2_pos
  have hY_ge_X : MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 :=
    (le_mul_of_one_le_left (Nat.zero_le _) hKd1).trans hY_gt.le
  have hF1_ge_e : e ≤ (F1Int t.1 t.2.1).natAbs :=
    (le_mul_of_one_le_left (Nat.zero_le _) hKw1).trans hF1_gt.le
  have he_pos : 1 ≤ e := by omega
  have hXZ_le : (MaxNorm2 t.1) ^ 2 * (MaxNorm2 t.2.2) ^ 2 ≤ Nat.floor B := by
    have hmul : e * ((MaxNorm2 t.1) ^ 2 * (MaxNorm2 t.2.2) ^ 2) ≤ e * Nat.floor B := by
      calc e * ((MaxNorm2 t.1) ^ 2 * (MaxNorm2 t.2.2) ^ 2)
          = MaxNorm2 t.1 * MaxNorm2 t.1 * MaxNorm2 t.2.2 * (e * MaxNorm2 t.2.2) := by ring
        _ ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * MaxNorm2 t.2.2 *
              ((F1Int t.1 t.2.1).natAbs * MaxNorm2 t.2.2) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hY_ge_X))
              (Nat.mul_le_mul_right _ hF1_ge_e)
        _ ≤ chartHeightNumer t.1 t.2.1 t.2.2 :=
            Nat.mul_le_mul_left _ (le_max_left _ _)
        _ ≤ e * Nat.floor B := hnum_le
    exact Nat.le_of_mul_le_mul_left hmul he_pos
  have hs_ne : sQuad t.2.2 t.1 ≠ 0 := sQuad_ne_zero_of_not_isSquare hx.ne_zero hnsq
  have hs_pos : 1 ≤ (sQuad t.2.2 t.1).natAbs := Int.natAbs_pos.mpr hs_ne
  have hek_s : e * k ∣ (sQuad t.2.2 t.1).natAbs := by
    rw [gcd_F1Int_F2Int_eq_sQuad_left hx.1 hy.1] at hek_dvd
    exact dvd_trans hek_dvd (Nat.gcd_dvd_right _ _)
  have hs_le : (sQuad t.2.2 t.1).natAbs ≤ 2 * (MaxNorm2 t.1) ^ 2 * MaxNorm2 t.2.2 := by
    unfold sQuad
    calc (t.2.2.2 * t.1.1 ^ 2 - t.2.2.1 * t.1.2 ^ 2).natAbs
        ≤ (t.2.2.2 * t.1.1 ^ 2).natAbs + (t.2.2.1 * t.1.2 ^ 2).natAbs :=
          Int.natAbs_sub_le _ _
      _ = t.2.2.2.natAbs * t.1.1.natAbs ^ 2 + t.2.2.1.natAbs * t.1.2.natAbs ^ 2 := by
          simp [Int.natAbs_mul, Int.natAbs_pow]
      _ ≤ MaxNorm2 t.2.2 * (MaxNorm2 t.1) ^ 2 + MaxNorm2 t.2.2 * (MaxNorm2 t.1) ^ 2 :=
          Nat.add_le_add
            (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_left (le_max_left _ _) 2))
            (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (le_max_right _ _) 2))
      _ = 2 * (MaxNorm2 t.1) ^ 2 * MaxNorm2 t.2.2 := by ring
  have he_le_s : e ≤ (sQuad t.2.2 t.1).natAbs :=
    (le_mul_of_one_le_right (Nat.zero_le e) hk).trans (Nat.le_of_dvd hs_pos hek_s)
  have h2Z_le : 2 * (MaxNorm2 t.1) ^ 2 * MaxNorm2 t.2.2 ≤
      (MaxNorm2 t.1) ^ 2 * (MaxNorm2 t.2.2) ^ 2 := by
    calc 2 * (MaxNorm2 t.1) ^ 2 * MaxNorm2 t.2.2
        = (MaxNorm2 t.1) ^ 2 * (2 * MaxNorm2 t.2.2) := by ring
      _ ≤ (MaxNorm2 t.1) ^ 2 * (MaxNorm2 t.2.2 * MaxNorm2 t.2.2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hZ2)
      _ = (MaxNorm2 t.1) ^ 2 * (MaxNorm2 t.2.2) ^ 2 := by ring
  have : e ≤ Nat.floor B := (he_le_s.trans hs_le).trans (h2Z_le.trans hXZ_le)
  omega

private def negPair2 (y : ℤ × ℤ) : ℤ × ℤ :=
  (-y.1, -y.2)

private lemma negPair2_involutive (y : ℤ × ℤ) : negPair2 (negPair2 y) = y := by
  cases y; simp [negPair2]

private lemma negPair2_injective : Function.Injective negPair2 :=
  Function.Involutive.injective negPair2_involutive

private lemma isCanon2_negPair2_iff_not {y : ℤ × ℤ} (hy : Int.gcd y.1 y.2 = 1) :
    IsCanon2 (negPair2 y) ↔ ¬ IsCanon2 y := by
  have hgcd_neg : Int.gcd (-y.1) (-y.2) = 1 := by
    unfold Int.gcd at hy ⊢; simpa using hy
  unfold IsCanon2 negPair2
  dsimp only
  constructor
  · rintro ⟨_, hneg | ⟨h0, h1⟩⟩ ⟨_, hpos | ⟨hy0, hy1⟩⟩ <;> omega
  · intro hnot
    refine ⟨hgcd_neg, ?_⟩
    rcases lt_trichotomy y.2 0 with hlt | h0 | hgt
    · exact Or.inl (by omega)
    · have habs1 : y.1.natAbs = 1 := by
        unfold Int.gcd at hy; simpa [h0] using hy
      rcases Int.natAbs_eq y.1 with hp | hn
      · exfalso; exact hnot ⟨hy, Or.inr ⟨h0, by omega⟩⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · exfalso; exact hnot ⟨hy, Or.inl hgt⟩

private lemma negPair2_mem_shavedYPrimFinset {B : ℝ} {e m : ℕ} {x z y : ℤ × ℤ}
    (hy : y ∈ shavedYPrimFinset B e m x z) :
    negPair2 y ∈ shavedYPrimFinset B e m x z := by
  obtain ⟨hysub, hgcd⟩ := Finset.mem_filter.mp hy
  obtain ⟨hbox, hY, hF1, hnum, hdvd⟩ := Finset.mem_filter.mp hysub
  have hM : MaxNorm2 (negPair2 y) = MaxNorm2 y := by
    unfold MaxNorm2 negPair2; simp
  have hF1_neg : F1Int x (negPair2 y) = -F1Int x y := by
    unfold F1Int negPair2; dsimp; ring
  have hF2_neg : F2Int x (negPair2 y) z = -F2Int x y z := by
    unfold F2Int negPair2; dsimp; ring
  have hnum_eq : chartHeightNumer x (negPair2 y) z = chartHeightNumer x y z := by
    unfold chartHeightNumer
    rw [hM, hF1_neg, hF2_neg, Int.natAbs_neg, Int.natAbs_neg]
  have hgcd_neg : Int.gcd (negPair2 y).1 (negPair2 y).2 = 1 := by
    unfold negPair2
    unfold Int.gcd at hgcd ⊢
    simpa using hgcd
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, hgcd_neg⟩
  · rw [mem_intBox2_iff, hM]; exact mem_intBox2_iff.mp hbox
  · rwa [hM]
  · rwa [hF1_neg, Int.natAbs_neg]
  · rwa [hnum_eq]
  · rw [hF1_neg]; exact dvd_neg.mpr hdvd

/-- Exact decoupling & `{y, -y}` sign-folding identity: for `B ≥ exp 32`,
`2` times the truncated Möbius congruence sum equals the `(e ≤ ⌊B⌋₊, k ≤ K_mob B)` sum of
`#(shavedYPrimFinset B e (e * k) x z)` over `(x, z) ∈ shavedXZPairs B (e * k)`. -/
private lemma two_mobius_main_eq_sum_shavedYPrim {B : ℝ} (hB : Real.exp 32 ≤ B) :
    2 * (∑ e ∈ Finset.Icc 1 (4 * Nat.floor B),
          ∑ k ∈ Finset.Icc 1 (K_mob B),
            (ArithmeticFunction.moebius k : ℝ) *
              ((mainCongruenceTriples B e k).card : ℝ)) =
      ∑ e ∈ Finset.Icc 1 (Nat.floor B),
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          (ArithmeticFunction.moebius k : ℝ) *
            (∑ xz ∈ shavedXZPairs B (e * k),
              ((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ)) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  let B_nat := Nat.floor B
  have htrim :
      (∑ e ∈ Finset.Icc 1 (4 * B_nat),
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          (ArithmeticFunction.moebius k : ℝ) * ((mainCongruenceTriples B e k).card : ℝ)) =
      ∑ e ∈ Finset.Icc 1 B_nat,
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          (ArithmeticFunction.moebius k : ℝ) * ((mainCongruenceTriples B e k).card : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun e he4 hnot => ?_
    obtain ⟨he1, _⟩ := Finset.mem_Icc.mp he4
    have he_gt : B_nat < e := by
      by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨he1, Nat.le_of_not_lt hle⟩)
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [mainCongruenceTriples_eq_empty_of_gt_floor hB he_gt hk1, Finset.card_empty,
      Nat.cast_zero, mul_zero]
  rw [htrim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he_mem => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk_mem => ?_
  have he1 : 1 ≤ e := (Finset.mem_Icc.mp he_mem).1
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hpoint :
      2 * ((mainCongruenceTriples B e k).card : ℝ) =
        ∑ xz ∈ shavedXZPairs B (e * k),
          ((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ) := by
    let M := mainCongruenceTriples B e k
    let XZ := shavedXZPairs B (e * k)
    let Fib_pos (xz : (ℤ × ℤ) × (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
      (shavedYPrimFinset B e (e * k) xz.1 xz.2).filter IsCanon2
    have hM_biU :
        M = XZ.biUnion (fun xz => (Fib_pos xz).image (fun y => (xz.1, (y, xz.2)))) := by
      ext ⟨x, y, z⟩
      simp only [M, XZ, Fib_pos, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro ht
        obtain ⟨ht_op, hZ, hX, hY, hF1, hnum, hek⟩ := Finset.mem_filter.mp ht
        obtain ⟨⟨hx, hy, hz, hF1_ne, hnsq⟩, hH_r⟩ := mem_openTriplesFinset_iff.mp ht_op
        have hH : chartHeightNat x y z ≤ B_nat := Nat.le_floor hH_r
        have hp := prod_maxNorm2_le_chartHeightNat (x := x) (y := y) (z := z) hF1_ne
        have hx_le : MaxNorm2 x ≤ B_nat := by
          have h1 : MaxNorm2 x ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
            calc MaxNorm2 x = (MaxNorm2 x * 1) * 1 := by ring
              _ ≤ (MaxNorm2 x * MaxNorm2 y) * (MaxNorm2 z) ^ 2 :=
                  Nat.mul_le_mul (Nat.mul_le_mul le_rfl hy.maxNorm2_pos)
                    (Nat.one_le_pow 2 _ hz.maxNorm2_pos)
          exact h1.trans (hp.trans hH)
        have hy_le : MaxNorm2 y ≤ B_nat := by
          have h1 : MaxNorm2 y ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
            calc MaxNorm2 y = (1 * MaxNorm2 y) * 1 := by ring
              _ ≤ (MaxNorm2 x * MaxNorm2 y) * (MaxNorm2 z) ^ 2 :=
                  Nat.mul_le_mul (Nat.mul_le_mul hx.maxNorm2_pos le_rfl)
                    (Nat.one_le_pow 2 _ hz.maxNorm2_pos)
          exact h1.trans (hp.trans hH)
        have hz_le : MaxNorm2 z ≤ B_nat := by
          have h1 : MaxNorm2 z ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
            calc MaxNorm2 z = (1 * 1) * (MaxNorm2 z * 1) := by ring
              _ ≤ (MaxNorm2 x * MaxNorm2 y) * (MaxNorm2 z * MaxNorm2 z) :=
                  Nat.mul_le_mul (Nat.mul_le_mul hx.maxNorm2_pos hy.maxNorm2_pos)
                    (Nat.mul_le_mul le_rfl hz.maxNorm2_pos)
              _ = (MaxNorm2 x * MaxNorm2 y) * (MaxNorm2 z) ^ 2 := by ring
          exact h1.trans (hp.trans hH)
        rw [gcd_F1Int_F2Int_eq_sQuad_left hx.1 hy.1] at hek
        have hek_s : ((e * k : ℕ) : ℤ) ∣ sQuad z x :=
          Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (dvd_trans hek (Nat.gcd_dvd_right _ _)))
        have hek_f1 : ((e * k : ℕ) : ℤ) ∣ F1Int x y :=
          Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (dvd_trans hek (Nat.gcd_dvd_left _ _)))
        refine ⟨(x, z), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨mem_intBox2_iff.mpr hx_le, mem_intBox2_iff.mpr hz_le⟩,
           hx, hz, hnsq, hZ, hX, hek_s⟩, y, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hy_le, hY, hF1, hnum, hek_f1⟩, hy.1⟩, hy⟩
      · rintro ⟨⟨x', z'⟩, hxz, y', hy', heq⟩
        dsimp only at heq hy'
        rcases Prod.mk.inj heq with ⟨hx_eq, hyz_eq⟩
        rcases Prod.mk.inj hyz_eq with ⟨hy_eq, hz_eq⟩
        cases hx_eq.symm; cases hy_eq.symm; cases hz_eq.symm
        obtain ⟨_, hx, hz, hnsq, hZ, hX, hek_s⟩ := Finset.mem_filter.mp hxz
        obtain ⟨hy_prim, hy⟩ := Finset.mem_filter.mp hy'
        obtain ⟨hy_sub, _⟩ := Finset.mem_filter.mp hy_prim
        obtain ⟨_, hY, hF1, hnum, hek_f1⟩ := Finset.mem_filter.mp hy_sub
        have hF1_pos : 1 ≤ (F1Int x y).natAbs := by omega
        have hF1_ne : F1Int x y ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
        have hek_gcd : e * k ∣ Int.gcd (F1Int x y) (F2Int x y z) := by
          rw [gcd_F1Int_F2Int_eq_sQuad_left hx.1 hy.1]
          exact Nat.dvd_gcd (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hek_f1))
            (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hek_s))
        let g := Int.gcd (F1Int x y) (F2Int x y z)
        have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h0 =>
          hF1_ne (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).1)
        have he_le_g : e ≤ g :=
          (le_mul_of_one_le_right (Nat.zero_le e) hk1).trans (Nat.le_of_dvd hg_pos hek_gcd)
        have hH_le : chartHeightNat x y z ≤ B_nat := by
          have hmul : g * chartHeightNat x y z ≤ g * B_nat := by
            calc g * chartHeightNat x y z
                = chartHeightNumer x y z := (chartHeightNumer_eq_gcd_mul x y z).symm
              _ ≤ e * B_nat := hnum
              _ ≤ g * B_nat := Nat.mul_le_mul_right B_nat he_le_g
          exact Nat.le_of_mul_le_mul_left hmul hg_pos
        have hH_r : (chartHeightNat x y z : ℝ) ≤ B :=
          (by exact_mod_cast hH_le : (chartHeightNat x y z : ℝ) ≤ (B_nat : ℝ)).trans
            (Nat.floor_le hB_pos.le)
        exact Finset.mem_filter.mpr
          ⟨mem_openTriplesFinset_iff.mpr ⟨⟨hx, hy, hz, hF1_ne, hnsq⟩, hH_r⟩,
           hZ, hX, hY, hF1, hnum, hek_gcd⟩
    have hM_card : M.card = ∑ xz ∈ XZ, (Fib_pos xz).card := by
      rw [hM_biU, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun xz _ => Finset.card_image_of_injective _ ?_
        intro y₁ y₂ h; exact (Prod.mk.inj (Prod.mk.inj h).2).1
      · intro xz₁ _ xz₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t h1 h2
        obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨y₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).2).symm
    have htwo_fib : ∀ xz ∈ XZ,
        2 * (Fib_pos xz).card = (shavedYPrimFinset B e (e * k) xz.1 xz.2).card := by
      intro xz _
      let P := shavedYPrimFinset B e (e * k) xz.1 xz.2
      let P_pos := P.filter IsCanon2
      let P_neg := P.filter (fun y => ¬ IsCanon2 y)
      have hpart : P.card = P_pos.card + P_neg.card :=
        (Finset.card_filter_add_card_filter_not (s := P) IsCanon2).symm
      have himg_eq : P_neg = P_pos.image negPair2 := by
        ext y
        simp only [P_neg, P_pos, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hyP, hnot⟩
          have hgcd : Int.gcd y.1 y.2 = 1 := (Finset.mem_filter.mp hyP).2
          exact ⟨negPair2 y, ⟨negPair2_mem_shavedYPrimFinset hyP,
            (isCanon2_negPair2_iff_not hgcd).mpr hnot⟩, negPair2_involutive y⟩
        · rintro ⟨u, ⟨huP, hucan⟩, rfl⟩
          have hgcd : Int.gcd u.1 u.2 = 1 := (Finset.mem_filter.mp huP).2
          exact ⟨negPair2_mem_shavedYPrimFinset huP, fun hc =>
            ((isCanon2_negPair2_iff_not hgcd).mp hc) hucan⟩
      have hneg_card : P_neg.card = P_pos.card := by
        rw [himg_eq]; exact Finset.card_image_of_injective P_pos negPair2_injective
      change 2 * P_pos.card = P.card
      omega
    have hnat : 2 * M.card = ∑ xz ∈ XZ, (shavedYPrimFinset B e (e * k) xz.1 xz.2).card := by
      rw [hM_card, Finset.mul_sum]
      exact Finset.sum_congr rfl htwo_fib
    exact_mod_cast hnat
  calc 2 * ((ArithmeticFunction.moebius k : ℝ) * ((mainCongruenceTriples B e k).card : ℝ))
      = (ArithmeticFunction.moebius k : ℝ) * (2 * ((mainCongruenceTriples B e k).card : ℝ)) := by
        ring
    _ = (ArithmeticFunction.moebius k : ℝ) *
          (∑ xz ∈ shavedXZPairs B (e * k),
            ((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ)) := by rw [hpoint]

/-! ### Subsection 3.2b: `P³ ≤ S²` Three-Fold Divisor (`τ₃`) Shell Bound on `sQuad z x` -/

private lemma sum_inv_Icc_le_local {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
  let K := Nat.log 2 N + 1
  let Sh (j : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (fun n => 2 ^ j ≤ n ∧ n < 2 * 2 ^ j)
  have hcov : Finset.Icc 1 N ⊆ (Finset.range K).biUnion Sh := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    let j := Nat.log 2 n
    have hj_lt : j < K := Nat.lt_succ_of_le (Nat.log_mono_right hnN)
    have hhi : n < 2 * 2 ^ j := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      rwa [pow_succ, mul_comm] at this
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨hn, Nat.pow_log_le_self 2 (by omega), hhi⟩⟩
  have hsh : ∀ j ∈ Finset.range K, (∑ n ∈ Sh j, (1 : ℝ) / (n : ℝ)) ≤ 1 := by
    intro j _
    have hsub : Sh j ⊆ Finset.Ico (2 ^ j) (2 * 2 ^ j) := fun n hn =>
      Finset.mem_Ico.mpr (Finset.mem_filter.mp hn).2
    have hcard : ((Sh j).card : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
      have hc : (Sh j).card ≤ 2 ^ j :=
        (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      exact_mod_cast hc
    have hp_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    calc (∑ n ∈ Sh j, (1 : ℝ) / (n : ℝ))
        ≤ ∑ _n ∈ Sh j, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hlo : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) :=
            by exact_mod_cast (Finset.mem_filter.mp hn).2.1
          exact div_le_div_of_nonneg_left zero_le_one hp_pos hlo
      _ = ((Sh j).card : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ j : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 := mul_one_div_cancel hp_pos.ne'
  have _ := hN
  calc (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ))
      ≤ ∑ n ∈ (Finset.range K).biUnion Sh, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    _ ≤ ∑ j ∈ Finset.range K, ∑ n ∈ Sh j, (1 : ℝ) / (n : ℝ) :=
        sum_biUnion_nonneg_le _ _ _ fun _ => by positivity
    _ ≤ ∑ _j ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum hsh
    _ = (K : ℝ) := by simp

private lemma sum_divisors_div_Icc_le_local {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ)) ≤
      ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 := by
  let S := Finset.Icc 1 N
  have h1 :
      (∑ n ∈ S, (n.divisors.card : ℝ) / (n : ℝ)) ≤
        ∑ ab ∈ S ×ˢ S, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
    let Sig := S.biUnion (fun n => n.divisors.image (fun a => (a, n / a)))
    have hpt : ∀ n ∈ S,
        (n.divisors.card : ℝ) / (n : ℝ) =
          ∑ a ∈ n.divisors, (1 : ℝ) / ((a : ℝ) * ((n / a : ℕ) : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      calc (n.divisors.card : ℝ) / (n : ℝ)
          = ∑ _a ∈ n.divisors, (1 : ℝ) / (n : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ = ∑ a ∈ n.divisors, (1 : ℝ) / ((a : ℝ) * ((n / a : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have hdvd : a ∣ n := (Nat.mem_divisors.mp ha).1
            rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have hdisj : ∀ n₁ ∈ S, ∀ n₂ ∈ S, n₁ ≠ n₂ →
        Disjoint (n₁.divisors.image (fun a => (a, n₁ / a)))
          (n₂.divisors.image (fun a => (a, n₂ / a))) := by
      intro n₁ _ n₂ _ hne
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp h2
      rcases Prod.mk.inj heq with ⟨ha_eq, hq_eq⟩
      have hd1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha₁).1
      have hd2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha₂).1
      exact hne (by rw [← hd1, ← hq_eq, ← ha_eq, hd2])
    have hsub : Sig ⊆ S ×ˢ S := by
      intro p hp
      obtain ⟨n, hn, hp_img⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp_img
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
      have hdvd : a ∣ n := (Nat.mem_divisors.mp ha).1
      have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hdvd hn1
      have haN : a ≤ N := (Nat.le_of_dvd hn1 hdvd).trans hnN
      have hq1 : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) ha1
      have hqN : n / a ≤ N := (Nat.div_le_self n a).trans hnN
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, Finset.mem_Icc.mpr ⟨hq1, hqN⟩⟩
    calc (∑ n ∈ S, (n.divisors.card : ℝ) / (n : ℝ))
        = ∑ n ∈ S, ∑ a ∈ n.divisors, (1 : ℝ) / ((a : ℝ) * ((n / a : ℕ) : ℝ)) :=
          Finset.sum_congr rfl hpt
      _ = ∑ n ∈ S, ∑ p ∈ n.divisors.image (fun a => (a, n / a)),
            (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          symm
          refine Finset.sum_image fun a₁ _ a₂ _ h => (Prod.mk.inj h).1
      _ = ∑ p ∈ Sig, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ ab ∈ S ×ˢ S, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hprod_sq : ∀ (f : ℕ → ℝ),
      (∑ ab ∈ S ×ˢ S, f ab.1 * f ab.2) = (∑ a ∈ S, f a) ^ 2 := fun f => by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hprod :
      (∑ ab ∈ S ×ˢ S, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))) =
        (∑ a ∈ S, (1 : ℝ) / (a : ℝ)) ^ 2 := by
    rw [← hprod_sq (fun a => (1 : ℝ) / (a : ℝ))]
    refine Finset.sum_congr rfl fun ab _ => by ring
  exact h1.trans (hprod ▸ pow_le_pow_left₀ (by positivity) (sum_inv_Icc_le_local hN) 2)

private lemma sum_divisors_sq_div_Icc_le_local {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) ≤
      ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 4 := by
  let S := Finset.Icc 1 N
  let Sig := S.biUnion (fun n => n.divisors.image (fun a => (a, n / a)))
  have hpt : ∀ n ∈ S,
      ((n.divisors.card : ℝ) ^ 2) / (n : ℝ) ≤
        ∑ a ∈ n.divisors,
          ((a.divisors.card : ℝ) / (a : ℝ)) *
            ((((n / a : ℕ).divisors.card : ℝ)) / ((n / a : ℕ) : ℝ)) := by
    intro n _
    calc ((n.divisors.card : ℝ) ^ 2) / (n : ℝ)
        = ∑ _a ∈ n.divisors, (n.divisors.card : ℝ) / (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ n.divisors,
            ((a.divisors.card : ℝ) * (((n / a : ℕ).divisors.card : ℝ))) /
              ((a : ℝ) * ((n / a : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hdvd : a ∣ n := (Nat.mem_divisors.mp ha).1
          have hmul : a * (n / a) = n := Nat.mul_div_cancel' hdvd
          have htau : (n.divisors.card : ℝ) ≤
              (a.divisors.card : ℝ) * (((n / a : ℕ).divisors.card : ℝ)) := by
            conv_lhs => rw [← hmul]
            exact_mod_cast card_divisors_mul_le a (n / a)
          have hn_cast : (n : ℝ) = (a : ℝ) * ((n / a : ℕ) : ℝ) := by
            rw [← Nat.cast_mul, hmul]
          rw [hn_cast]
          exact div_le_div_of_nonneg_right htau (by positivity)
      _ = ∑ a ∈ n.divisors,
            ((a.divisors.card : ℝ) / (a : ℝ)) *
              ((((n / a : ℕ).divisors.card : ℝ)) / ((n / a : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => by ring
  have hdisj : ∀ n₁ ∈ S, ∀ n₂ ∈ S, n₁ ≠ n₂ →
      Disjoint (n₁.divisors.image (fun a => (a, n₁ / a)))
        (n₂.divisors.image (fun a => (a, n₂ / a))) := by
    intro n₁ _ n₂ _ hne
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp h2
    rcases Prod.mk.inj heq with ⟨ha_eq, hq_eq⟩
    have hd1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha₁).1
    have hd2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha₂).1
    exact hne (by rw [← hd1, ← hq_eq, ← ha_eq, hd2])
  have hsub : Sig ⊆ S ×ˢ S := by
    intro p hp
    obtain ⟨n, hn, hp_img⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp_img
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hdvd : a ∣ n := (Nat.mem_divisors.mp ha).1
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hdvd hn1
    have haN : a ≤ N := (Nat.le_of_dvd hn1 hdvd).trans hnN
    have hq1 : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) ha1
    have hqN : n / a ≤ N := (Nat.div_le_self n a).trans hnN
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, Finset.mem_Icc.mpr ⟨hq1, hqN⟩⟩
  have hprod_sq : ∀ (f : ℕ → ℝ),
      (∑ ab ∈ S ×ˢ S, f ab.1 * f ab.2) = (∑ a ∈ S, f a) ^ 2 := fun f => by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  let g_fn (a : ℕ) : ℝ := (a.divisors.card : ℝ) / (a : ℝ)
  have h1 :
      (∑ n ∈ S, ((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) ≤
        (∑ a ∈ S, g_fn a) ^ 2 := by
    calc (∑ n ∈ S, ((n.divisors.card : ℝ) ^ 2) / (n : ℝ))
        ≤ ∑ n ∈ S, ∑ a ∈ n.divisors, g_fn a * g_fn (n / a) :=
          Finset.sum_le_sum hpt
      _ = ∑ n ∈ S, ∑ p ∈ n.divisors.image (fun a => (a, n / a)), g_fn p.1 * g_fn p.2 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          symm
          refine Finset.sum_image fun a₁ _ a₂ _ h => (Prod.mk.inj h).1
      _ = ∑ p ∈ Sig, g_fn p.1 * g_fn p.2 :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ ab ∈ S ×ˢ S, g_fn ab.1 * g_fn ab.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ a ∈ S, g_fn a) ^ 2 := hprod_sq g_fn
  calc (∑ n ∈ S, ((n.divisors.card : ℝ) ^ 2) / (n : ℝ))
      ≤ (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2) ^ 2 :=
        h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => by positivity)
          (sum_divisors_div_Icc_le_local hN) 2)
    _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 4 := by ring

private lemma sum_divisors_sq_Icc_le_local {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ 2)) ≤
      (N : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 4 := by
  calc (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ 2))
      ≤ ∑ n ∈ Finset.Icc 1 N, (N : ℝ) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
        calc ((n.divisors.card : ℝ) ^ 2)
            = (n : ℝ) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) := by
              field_simp [hn_pos.ne']
          _ ≤ (N : ℝ) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (N : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (sum_divisors_sq_div_Icc_le_local hN) (Nat.cast_nonneg N)

/-- **Three-Fold Divisor `P³ ≤ S²` Bound (`τ₃(S) ≤ 3 ∑_{P ∣ S, P³ ≤ S²} τ(P)`)**:
Every ordered triple `d₁ * d₂ * d₃ = S` (`S ≥ 1`) has a largest factor `max(d₁, d₂, d₃)`, so the
product `P` of the other two factors divides `S` and satisfies `P³ ≤ S²`. -/
private lemma sum_divisors_card_divisors_le {S : ℕ} (hS : 1 ≤ S) :
    (∑ m ∈ S.divisors, m.divisors.card) ≤
      3 * (∑ P ∈ S.divisors.filter (fun P => P ^ 3 ≤ S ^ 2), P.divisors.card) := by
  have hS0 : S ≠ 0 := by omega
  let T₃ : Finset ((ℕ × ℕ) × ℕ) :=
    S.divisors.biUnion (fun m => m.divisors.image (fun d₁ => ((d₁, m / d₁), S / m)))
  have hT3_card : T₃.card = ∑ m ∈ S.divisors, m.divisors.card := by
    dsimp [T₃]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m _ => Finset.card_image_of_injective _ ?_
      intro a₁ a₂ h; exact (Prod.mk.inj (Prod.mk.inj h).1).1
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp h2
      rcases Prod.mk.inj (Prod.mk.inj heq).1 with ⟨ha_eq, hq_eq⟩
      have hd1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha₁).1
      have hd2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha₂).1
      exact hne (by rw [← hd1, ← hq_eq, ← ha_eq, hd2])
  let D_small := S.divisors.filter (fun P => P ^ 3 ≤ S ^ 2)
  let trip3 (P a : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
    {((a, P / a), S / P), ((a, S / P), P / a), ((S / P, a), P / a)}
  have hsub : T₃ ⊆ D_small.biUnion (fun P => P.divisors.biUnion (trip3 P)) := by
    intro t ht
    obtain ⟨m, hm, ht_img⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp ht_img
    have hm_dvd : m ∣ S := (Nat.mem_divisors.mp hm).1
    have hd₁_dvd : d₁ ∣ m := (Nat.mem_divisors.mp hd₁).1
    let d₂ := m / d₁
    let d₃ := S / m
    have hd12 : d₁ * d₂ = m := Nat.mul_div_cancel' hd₁_dvd
    have hmd3 : m * d₃ = S := Nat.mul_div_cancel' hm_dvd
    have hprod : d₁ * d₂ * d₃ = S := by rw [hd12, hmd3]
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos (dvd_trans hd₁_dvd hm_dvd) hS
    have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hprod; simp at hprod; omega
    have hd₃_pos : 1 ≤ d₃ := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hprod; simp at hprod; omega
    have hcube : ∀ u v w : ℕ, u ≤ w → v ≤ w → (u * v) ^ 3 ≤ (u * v * w) ^ 2 := by
      intro u v w huw hvw
      have huv : u * v ≤ w * w := Nat.mul_le_mul huw hvw
      calc (u * v) ^ 3 = (u * v) ^ 2 * (u * v) := by ring
        _ ≤ (u * v) ^ 2 * (w * w) := Nat.mul_le_mul_left _ huv
        _ = (u * v * w) ^ 2 := by ring
    rcases le_total d₁ d₃ with h13 | h31
    · rcases le_total d₂ d₃ with h23 | h32
      · have hP_sm : m ∈ D_small := Finset.mem_filter.mpr
          ⟨hm, by rw [← hd12, ← hprod]; exact hcube d₁ d₂ d₃ h13 h23⟩
        refine Finset.mem_biUnion.mpr ⟨m, hP_sm, Finset.mem_biUnion.mpr ⟨d₁, hd₁, ?_⟩⟩
        show ((d₁, d₂), d₃) ∈ trip3 m d₁
        simp [trip3, d₂, d₃]
      · let P := d₁ * d₃
        have hP0 : P ≠ 0 := by positivity
        have hP_dvd : P ∣ S := ⟨d₂, by rw [← hprod]; dsimp [P]; ring⟩
        have hP_sm : P ∈ D_small := Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hP_dvd, hS0⟩, by
            have hc := hcube d₁ d₃ d₂ (h13.trans h32) h32
            have he : d₁ * d₃ * d₂ = S := by rw [← hprod]; ring
            rwa [he] at hc⟩
        have ha_mem : d₁ ∈ P.divisors := Nat.mem_divisors.mpr ⟨⟨d₃, rfl⟩, hP0⟩
        have hPa : P / d₁ = d₃ := Nat.mul_div_right d₃ hd₁_pos
        have hSP : S / P = d₂ :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd₁_pos hd₃_pos)
            (by rw [Nat.mul_div_cancel' hP_dvd, ← hprod]; ring)
        refine Finset.mem_biUnion.mpr ⟨P, hP_sm, Finset.mem_biUnion.mpr ⟨d₁, ha_mem, ?_⟩⟩
        show ((d₁, d₂), d₃) ∈ trip3 P d₁
        simp [trip3, hPa, hSP]
    · rcases le_total d₂ d₁ with h21 | h12
      · let P := d₂ * d₃
        have hP0 : P ≠ 0 := by positivity
        have hP_dvd : P ∣ S := ⟨d₁, by rw [← hprod]; dsimp [P]; ring⟩
        have hP_sm : P ∈ D_small := Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hP_dvd, hS0⟩, by
            have hc := hcube d₂ d₃ d₁ h21 h31
            have he : d₂ * d₃ * d₁ = S := by rw [← hprod]; ring
            rwa [he] at hc⟩
        have ha_mem : d₂ ∈ P.divisors := Nat.mem_divisors.mpr ⟨⟨d₃, rfl⟩, hP0⟩
        have hPa : P / d₂ = d₃ := Nat.mul_div_right d₃ hd₂_pos
        have hSP : S / P = d₁ :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd₂_pos hd₃_pos)
            (by rw [Nat.mul_div_cancel' hP_dvd, ← hprod]; ring)
        refine Finset.mem_biUnion.mpr ⟨P, hP_sm, Finset.mem_biUnion.mpr ⟨d₂, ha_mem, ?_⟩⟩
        show ((d₁, d₂), d₃) ∈ trip3 P d₂
        simp [trip3, hPa, hSP]
      · let P := d₁ * d₃
        have hP0 : P ≠ 0 := by positivity
        have hP_dvd : P ∣ S := ⟨d₂, by rw [← hprod]; dsimp [P]; ring⟩
        have hP_sm : P ∈ D_small := Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hP_dvd, hS0⟩, by
            have hc := hcube d₁ d₃ d₂ h12 (h31.trans h12)
            have he : d₁ * d₃ * d₂ = S := by rw [← hprod]; ring
            rwa [he] at hc⟩
        have ha_mem : d₁ ∈ P.divisors := Nat.mem_divisors.mpr ⟨⟨d₃, rfl⟩, hP0⟩
        have hPa : P / d₁ = d₃ := Nat.mul_div_right d₃ hd₁_pos
        have hSP : S / P = d₂ :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd₁_pos hd₃_pos)
            (by rw [Nat.mul_div_cancel' hP_dvd, ← hprod]; ring)
        refine Finset.mem_biUnion.mpr ⟨P, hP_sm, Finset.mem_biUnion.mpr ⟨d₁, ha_mem, ?_⟩⟩
        show ((d₁, d₂), d₃) ∈ trip3 P d₁
        simp [trip3, hPa, hSP]
  have htrip_le : ∀ P a : ℕ, (trip3 P a).card ≤ 3 := fun P a => by
    dsimp [trip3]
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  rw [← hT3_card]
  calc T₃.card
      ≤ (D_small.biUnion (fun P => P.divisors.biUnion (trip3 P))).card := Finset.card_le_card hsub
    _ ≤ ∑ P ∈ D_small, (P.divisors.biUnion (trip3 P)).card := Finset.card_biUnion_le
    _ ≤ ∑ P ∈ D_small, ∑ a ∈ P.divisors, (trip3 P a).card :=
        Finset.sum_le_sum fun P _ => Finset.card_biUnion_le
    _ ≤ ∑ P ∈ D_small, ∑ _a ∈ P.divisors, 3 :=
        Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun a _ => htrip_le P a
    _ = 3 * ∑ P ∈ D_small, P.divisors.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => by simp [mul_comm]

private lemma nat_log2_add_one_le_seven_log {B : ℝ} (hB : Real.exp 32 ≤ B)
    {N : ℕ} (hN : (N : ℝ) ≤ 7 * B ^ 2) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 7 * Real.log B := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  by_cases hN0 : N = 0
  · subst hN0; simp; linarith
  · let K := Nat.log 2 N
    have h2K : (2 : ℝ) ^ K ≤ (N : ℝ) := by
      have hn : 2 ^ K ≤ N := Nat.pow_log_le_self 2 hN0
      exact_mod_cast hn
    have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at this; linarith
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    have hB_ge7 : (7 : ℝ) ≤ B := by
      have h32 : (7 : ℝ) ≤ 32 + 1 := by norm_num
      exact h32.trans ((Real.add_one_le_exp 32).trans hB)
    have hexp_K : Real.exp ((K : ℝ) * (1 / 2 : ℝ)) ≤ Real.exp (3 * Real.log B) := by
      rw [Real.exp_nat_mul]
      calc (Real.exp (1 / 2 : ℝ)) ^ K
          ≤ (2 : ℝ) ^ K := pow_le_pow_left₀ (Real.exp_nonneg _) he_half K
        _ ≤ (N : ℝ) := h2K
        _ ≤ 7 * B ^ 2 := hN
        _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right hB_ge7 (sq_nonneg B)
        _ = Real.exp (Real.log B) * (Real.exp (Real.log B) * Real.exp (Real.log B)) := by
            rw [Real.exp_log hB_pos]; ring
        _ = Real.exp (3 * Real.log B) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hK_le : (K : ℝ) ≤ 6 * Real.log B := by
      have := Real.exp_le_exp.mp hexp_K; linarith
    change ((K + 1 : ℕ) : ℝ) ≤ 7 * Real.log B
    push_cast; linarith

private lemma sum_zHalfSet_gcd_inv_sqrt_le {Z₀ g_z : ℕ} (hZ₀ : 1 ≤ Z₀) (hgz : 1 ≤ g_z) :
    (∑ z ∈ (zHalfSet Z₀).filter (fun z => g_z ∣ (z.1 * z.2).natAbs),
      (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) ≤
    64 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ) := by
  let Z_f := (zHalfSet Z₀).filter (fun z => g_z ∣ (z.1 * z.2).natAbs)
  let A_box := (Finset.Icc 1 (2 * Z₀)) ×ˢ (Finset.Icc 1 (2 * Z₀))
  let A_f := A_box.filter (fun p => Z₀ ≤ p.2 ∧ g_z ∣ p.1 * p.2)
  have hfib_le4 : ∀ p ∈ A_f,
      ((Z_f.filter (fun z => (z.1.natAbs, z.2.natAbs) = p)).card : ℝ) ≤ 4 := by
    rintro ⟨a₁, a₂⟩ _
    let S4 : Finset (ℤ × ℤ) :=
      {((a₁ : ℤ), (a₂ : ℤ)), (-(a₁ : ℤ), (a₂ : ℤ)),
       ((a₁ : ℤ), -(a₂ : ℤ)), (-(a₁ : ℤ), -(a₂ : ℤ))}
    have hsub : Z_f.filter (fun z => (z.1.natAbs, z.2.natAbs) = (a₁, a₂)) ⊆ S4 := by
      intro ⟨z₁, z₂⟩ hz
      obtain ⟨_, heq⟩ := Finset.mem_filter.mp hz
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      dsimp [S4]
      rcases Int.natAbs_eq z₁ with hz1 | hz1 <;> rcases Int.natAbs_eq z₂ with hz2 | hz2 <;>
        (rw [h1] at hz1; rw [h2] at hz2; simp [hz1, hz2])
    have hc : (Z_f.filter (fun z => (z.1.natAbs, z.2.natAbs) = (a₁, a₂))).card ≤ 4 :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1))
    exact_mod_cast hc
  have hmap_in : ∀ z ∈ Z_f, (z.1.natAbs, z.2.natAbs) ∈ A_f := by
    intro z hz
    obtain ⟨hzh, hdvd⟩ := Finset.mem_filter.mp hz
    obtain ⟨hbox, _, hz1, hz2, _, hz_le, hz2_lo, hz2_hi⟩ := Finset.mem_filter.mp hzh
    have h1_lo : 1 ≤ z.1.natAbs := Int.natAbs_pos.mpr hz1
    have h1_hi : z.1.natAbs ≤ 2 * Z₀ := hz_le.trans hz2_hi.le
    have h2_lo : 1 ≤ z.2.natAbs := hZ₀.trans hz2_lo
    have h2_hi : z.2.natAbs ≤ 2 * Z₀ := hz2_hi.le
    rw [Int.natAbs_mul] at hdvd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1_lo, h1_hi⟩,
        Finset.mem_Icc.mpr ⟨h2_lo, h2_hi⟩⟩, hz2_lo, hdvd⟩
  have hto_A :
      (∑ z ∈ Z_f, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) ≤
        4 * ∑ p ∈ A_f, (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ)) := by
    have hpart : Z_f = A_f.biUnion (fun p => Z_f.filter (fun z => (z.1.natAbs, z.2.natAbs) = p)) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hz => ⟨(z.1.natAbs, z.2.natAbs), hmap_in z hz, hz, rfl⟩,
        fun ⟨_, _, hz, _⟩ => hz⟩
    have hdisj : ∀ p₁ ∈ A_f, ∀ p₂ ∈ A_f, p₁ ≠ p₂ →
        Disjoint (Z_f.filter (fun z => (z.1.natAbs, z.2.natAbs) = p₁))
          (Z_f.filter (fun z => (z.1.natAbs, z.2.natAbs) = p₂)) := by
      intro p₁ _ p₂ _ hne
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have heq_f : ∀ z ∈ Z_f.filter (fun z => (z.1.natAbs, z.2.natAbs) = p),
        (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)) =
          (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ)) := by
      intro z hz
      have h := (Finset.mem_filter.mp hz).2
      rw [Int.natAbs_mul, ← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2]
    rw [Finset.sum_congr rfl heq_f, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hfib_le4 p hp) (by positivity)
  let Q_set (g₁ : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 ((2 * Z₀) / g₁)) ×ˢ (Finset.Icc 1 ((2 * Z₀) / (g_z / g₁)))
  have hAf_cov :
      A_f ⊆ g_z.divisors.biUnion
        (fun g₁ => (Q_set g₁).image (fun q => (g₁ * q.1, (g_z / g₁) * q.2))) := by
    rintro ⟨a₁, a₂⟩ hp
    obtain ⟨hbox, _, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha₁_m, ha₂_m⟩ := Finset.mem_product.mp hbox
    obtain ⟨ha₁_lo, ha₁_hi⟩ := Finset.mem_Icc.mp ha₁_m
    obtain ⟨ha₂_lo, ha₂_hi⟩ := Finset.mem_Icc.mp ha₂_m
    let g₁ := Nat.gcd g_z a₁
    have hg₁_pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_left a₁ hgz
    have hg₁_dvd_gz : g₁ ∣ g_z := Nat.gcd_dvd_left g_z a₁
    have hg₁_dvd_a₁ : g₁ ∣ a₁ := Nat.gcd_dvd_right g_z a₁
    let g₂ := g_z / g₁
    let q₁ := a₁ / g₁
    have hg12 : g₁ * g₂ = g_z := Nat.mul_div_cancel' hg₁_dvd_gz
    have ha1_eq : g₁ * q₁ = a₁ := Nat.mul_div_cancel' hg₁_dvd_a₁
    have hcop : Nat.Coprime g₂ q₁ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_of_mul_eq_mul_left hg₁_pos
      rw [← Nat.gcd_mul_left, hg12, ha1_eq, mul_one]
    have hg₂_dvd_a₂ : g₂ ∣ a₂ := by
      have hd' : (g₁ * g₂) ∣ (g₁ * q₁) * a₂ := by rwa [hg12, ha1_eq]
      rw [mul_assoc] at hd'
      exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg₁_pos).mp hd')
    let q₂ := a₂ / g₂
    have ha2_eq : g₂ * q₂ = a₂ := Nat.mul_div_cancel' hg₂_dvd_a₂
    have hg₂_pos : 1 ≤ g₂ := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hg12; simp at hg12; omega
    have hq₁_pos : 1 ≤ q₁ := Nat.div_pos (Nat.le_of_dvd ha₁_lo hg₁_dvd_a₁) hg₁_pos
    have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd ha₂_lo hg₂_dvd_a₂) hg₂_pos
    have hq₁_hi : q₁ ≤ (2 * Z₀) / g₁ := (Nat.le_div_iff_mul_le hg₁_pos).mpr (by rw [mul_comm, ha1_eq]; exact ha₁_hi)
    have hq₂_hi : q₂ ≤ (2 * Z₀) / g₂ := (Nat.le_div_iff_mul_le hg₂_pos).mpr (by rw [mul_comm, ha2_eq]; exact ha₂_hi)
    exact Finset.mem_biUnion.mpr ⟨g₁, Nat.mem_divisors.mpr ⟨hg₁_dvd_gz, by omega⟩,
      Finset.mem_image.mpr ⟨(q₁, q₂),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq₁_pos, hq₁_hi⟩,
          Finset.mem_Icc.mpr ⟨hq₂_pos, hq₂_hi⟩⟩,
        Prod.ext ha1_eq ha2_eq⟩⟩
  have hZ₀_pos : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast hZ₀
  have hgz_pos : (0 : ℝ) < (g_z : ℝ) := by exact_mod_cast hgz
  have hAf_sum :
      (∑ p ∈ A_f, (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ))) ≤
        16 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ) := by
    let f_val (p : ℕ × ℕ) : ℝ :=
      if Z₀ ≤ p.2 then (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ)) else 0
    have hf_eq : ∀ p ∈ A_f, (1 : ℝ) / Real.sqrt (((p.1 * p.2 : ℕ) : ℝ)) = f_val p := by
      intro p hp; dsimp [f_val]; split_ifs with h
      · rfl
      · exact absurd (Finset.mem_filter.mp hp).2.1 h
    have hg1_bound : ∀ g₁ ∈ g_z.divisors,
        (∑ p ∈ (Q_set g₁).image (fun q => (g₁ * q.1, (g_z / g₁) * q.2)), f_val p) ≤
          16 * (Z₀ : ℝ) / (g_z : ℝ) := by
      intro g₁ hg₁
      have hg₁_dvd : g₁ ∣ g_z := (Nat.mem_divisors.mp hg₁).1
      have hg₁_pos : 1 ≤ g₁ := Nat.pos_of_dvd_of_pos hg₁_dvd hgz
      let g₂ := g_z / g₁
      have hg12 : g₁ * g₂ = g_z := Nat.mul_div_cancel' hg₁_dvd
      have hg₂_pos : 1 ≤ g₂ := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hg12; simp at hg12; omega
      have hg₁_r : (0 : ℝ) < (g₁ : ℝ) := by exact_mod_cast hg₁_pos
      have hg₂_r : (0 : ℝ) < (g₂ : ℝ) := by exact_mod_cast hg₂_pos
      have hinj : Set.InjOn (fun q : ℕ × ℕ => (g₁ * q.1, g₂ * q.2)) (Q_set g₁ : Set (ℕ × ℕ)) := by
        intro u _ v _ h
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg₁_pos (Prod.mk.inj h).1)
          (Nat.eq_of_mul_eq_mul_left hg₂_pos (Prod.mk.inj h).2)
      rw [Finset.sum_image hinj]
      have hpt : ∀ q ∈ Q_set g₁,
          f_val (g₁ * q.1, g₂ * q.2) ≤
            (1 / (Real.sqrt (g₁ : ℝ) * Real.sqrt (Z₀ : ℝ))) *
              ((1 : ℝ) / Real.sqrt (q.1 : ℝ)) := by
        intro q hq
        dsimp [f_val]
        split_ifs with hZ_le
        · have hq₁_pos : 1 ≤ q.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hq).1).1
          have hq₁_r : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hq₁_pos
          have hmul_ge : (g₁ : ℝ) * (q.1 : ℝ) * (Z₀ : ℝ) ≤
              (((g₁ * q.1 * (g₂ * q.2) : ℕ) : ℝ)) := by
            push_cast
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hZ_le) (by positivity)
          have hsq_ge :
              Real.sqrt (g₁ : ℝ) * Real.sqrt (Z₀ : ℝ) * Real.sqrt (q.1 : ℝ) ≤
                Real.sqrt (((g₁ * q.1 * (g₂ * q.2) : ℕ) : ℝ)) := by
            have hprod_sq :
                Real.sqrt (g₁ : ℝ) * Real.sqrt (Z₀ : ℝ) * Real.sqrt (q.1 : ℝ) =
                  Real.sqrt ((g₁ : ℝ) * (q.1 : ℝ) * (Z₀ : ℝ)) := by
              rw [← Real.sqrt_mul hg₁_r.le, ← Real.sqrt_mul (by positivity)]
              congr 1; ring
            rw [hprod_sq]
            exact Real.sqrt_le_sqrt hmul_ge
          calc (1 : ℝ) / Real.sqrt (((g₁ * q.1 * (g₂ * q.2) : ℕ) : ℝ))
              ≤ (1 : ℝ) / (Real.sqrt (g₁ : ℝ) * Real.sqrt (Z₀ : ℝ) * Real.sqrt (q.1 : ℝ)) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_ge
            _ = (1 / (Real.sqrt (g₁ : ℝ) * Real.sqrt (Z₀ : ℝ))) *
                  ((1 : ℝ) / Real.sqrt (q.1 : ℝ)) := by ring
        · positivity
      let N₁ := (2 * Z₀) / g₁
      let N₂ := (2 * Z₀) / g₂
      have hN1_r : (N₁ : ℝ) ≤ (2 * (Z₀ : ℝ)) / (g₁ : ℝ) := by
        rw [le_div_iff₀ hg₁_r]
        have : N₁ * g₁ ≤ 2 * Z₀ := Nat.div_mul_le_self (2 * Z₀) g₁
        exact_mod_cast this
      have hN2_r : (N₂ : ℝ) ≤ (2 * (Z₀ : ℝ)) / (g₂ : ℝ) := by
        rw [le_div_iff₀ hg₂_r]
        have : N₂ * g₂ ≤ 2 * Z₀ := Nat.div_mul_le_self (2 * Z₀) g₂
        exact_mod_cast this
      have hcard2 : ((Finset.Icc 1 N₂).card : ℝ) ≤ (2 * (Z₀ : ℝ)) / (g₂ : ℝ) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]; exact hN2_r
      have hsum1 : (∑ q₁ ∈ Finset.Icc 1 N₁, (1 : ℝ) / Real.sqrt (q₁ : ℝ)) ≤
          (4 * Real.sqrt (Z₀ : ℝ)) / Real.sqrt (g₁ : ℝ) := by
        calc (∑ q₁ ∈ Finset.Icc 1 N₁, (1 : ℝ) / Real.sqrt (q₁ : ℝ))
            ≤ 2 * Real.sqrt (N₁ : ℝ) := sum_inv_sqrt_Icc_le N₁
          _ ≤ 2 * Real.sqrt ((2 * (Z₀ : ℝ)) / (g₁ : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN1_r) (by norm_num)
          _ = 2 * (Real.sqrt 2 * Real.sqrt (Z₀ : ℝ) / Real.sqrt (g₁ : ℝ)) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
          _ ≤ (4 * Real.sqrt (Z₀ : ℝ)) / Real.sqrt (g₁ : ℝ) := by
              have hs2 : Real.sqrt 2 ≤ 2 := by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
                exact Real.sqrt_le_sqrt (by norm_num)
              have hfac : 2 * (Real.sqrt 2 * Real.sqrt (Z₀ : ℝ) / Real.sqrt (g₁ : ℝ)) =
                  (2 * Real.sqrt 2) * (Real.sqrt (Z₀ : ℝ) / Real.sqrt (g₁ : ℝ)) := by ring
              have hfac2 : (4 * Real.sqrt (Z₀ : ℝ)) / Real.sqrt (g₁ : ℝ) =
                  4 * (Real.sqrt (Z₀ : ℝ) / Real.sqrt (g₁ : ℝ)) := by ring
              rw [hfac, hfac2]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc (∑ q ∈ Q_set g₁, f_val (g₁ * q.1, g₂ * q.2))
          ≤ ∑ q ∈ Q_set g₁,
              (1 / (Real.sqrt (g₁ : ℝ) * Real.sqrt (Z₀ : ℝ))) *
                ((1 : ℝ) / Real.sqrt (q.1 : ℝ)) := Finset.sum_le_sum hpt
        _ = (1 / (Real.sqrt (g₁ : ℝ) * Real.sqrt (Z₀ : ℝ))) *
              (((Finset.Icc 1 N₂).card : ℝ) *
                (∑ q₁ ∈ Finset.Icc 1 N₁, (1 : ℝ) / Real.sqrt (q₁ : ℝ))) := by
            dsimp [Q_set, N₁, N₂, g₂]
            rw [Finset.sum_product]
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            ring
        _ ≤ (1 / (Real.sqrt (g₁ : ℝ) * Real.sqrt (Z₀ : ℝ))) *
              (((2 * (Z₀ : ℝ)) / (g₂ : ℝ)) * ((4 * Real.sqrt (Z₀ : ℝ)) / Real.sqrt (g₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hcard2 hsum1
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
              (by positivity)
        _ = (8 * (Z₀ : ℝ)) / ((g₁ : ℝ) * (g₂ : ℝ)) := by
            have hsq1 : Real.sqrt (g₁ : ℝ) * Real.sqrt (g₁ : ℝ) = (g₁ : ℝ) :=
              Real.mul_self_sqrt hg₁_r.le
            have hsZ_ne : Real.sqrt (Z₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hZ₀_pos).ne'
            have hsg1_ne : Real.sqrt (g₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hg₁_r).ne'
            field_simp [hsZ_ne, hsg1_ne, hg₂_r.ne']
            rw [sq, hsq1]; ring
        _ = (8 * (Z₀ : ℝ)) / (g_z : ℝ) := by rw [← Nat.cast_mul, hg12]
        _ ≤ 16 * (Z₀ : ℝ) / (g_z : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hgz_pos.le
    rw [Finset.sum_congr rfl hf_eq]
    calc (∑ p ∈ A_f, f_val p)
        ≤ ∑ p ∈ g_z.divisors.biUnion
            (fun g₁ => (Q_set g₁).image (fun q => (g₁ * q.1, (g_z / g₁) * q.2))), f_val p :=
          Finset.sum_le_sum_of_subset_of_nonneg hAf_cov fun _ _ _ => by
            dsimp [f_val]; split_ifs <;> positivity
      _ ≤ ∑ g₁ ∈ g_z.divisors,
            ∑ p ∈ (Q_set g₁).image (fun q => (g₁ * q.1, (g_z / g₁) * q.2)), f_val p :=
          sum_biUnion_nonneg_le _ _ _ fun _ => by dsimp [f_val]; split_ifs <;> positivity
      _ ≤ ∑ _g₁ ∈ g_z.divisors, (16 * (Z₀ : ℝ) / (g_z : ℝ)) := Finset.sum_le_sum hg1_bound
      _ = 16 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc (∑ z ∈ Z_f, (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ)))
      ≤ 4 * (16 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ)) :=
        hto_A.trans (mul_le_mul_of_nonneg_left hAf_sum (by norm_num))
    _ = 64 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ) := by ring

private lemma sum_divisors_cubed_div_mul_sqrt_le (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) ^ 3) / ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
      18 * divisorsPow16Const := by
  have hC1 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hstep : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by
    have hs := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at hs
  have hstep4 : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a ^ 4 ≤ b ^ 4 → a ≤ b := fun a b ha hb h =>
    hstep a b ha hb (hstep (a ^ 2) (b ^ 2) (sq_nonneg a) (sq_nonneg b)
      (calc (a ^ 2) ^ 2 = a ^ 4 := by ring
        _ ≤ b ^ 4 := h
        _ = (b ^ 2) ^ 2 := by ring))
  have hpt : ∀ n ∈ Finset.Icc 1 M,
      ((n.divisors.card : ℝ) ^ 3) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        divisorsPow16Const / ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h16 : ((n.divisors.card : ℝ) ^ 16) ≤ divisorsPow16Const * (n : ℝ) :=
      (exists_divisors_pow_le_real 16 (by omega)).choose_spec.2 n hn1
    have hd_ge1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      have : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
      exact_mod_cast this
    have h12 : ((n.divisors.card : ℝ) ^ 3) ^ 4 ≤
        (divisorsPow16Const * Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 := by
      have hss4 : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 = (n : ℝ) := by
        have h1 : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = Real.sqrt (n : ℝ) :=
          Real.sq_sqrt (Real.sqrt_nonneg _)
        calc (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4
            = ((Real.sqrt (Real.sqrt (n : ℝ))) ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [h1]
          _ = (n : ℝ) := Real.sq_sqrt (by positivity)
      calc ((n.divisors.card : ℝ) ^ 3) ^ 4
          = (n.divisors.card : ℝ) ^ 12 * 1 := by ring
        _ ≤ (n.divisors.card : ℝ) ^ 12 * (n.divisors.card : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hd_ge1) (by positivity)
        _ = (n.divisors.card : ℝ) ^ 16 := by ring
        _ ≤ divisorsPow16Const * (n : ℝ) := h16
        _ = (divisorsPow16Const * 1) * (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 := by rw [hss4]; ring
        _ ≤ (divisorsPow16Const * divisorsPow16Const ^ 3) *
              (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (one_le_pow₀ hC1) (by positivity)) (by positivity)
        _ = (divisorsPow16Const * Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 := by ring
    have h3 : (n.divisors.card : ℝ) ^ 3 ≤
        divisorsPow16Const * Real.sqrt (Real.sqrt (n : ℝ)) :=
      hstep4 _ _ (by positivity) (by positivity) h12
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hss_pos : (0 : ℝ) < Real.sqrt (Real.sqrt (n : ℝ)) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    calc ((n.divisors.card : ℝ) ^ 3) / ((n : ℝ) * Real.sqrt (n : ℝ))
        ≤ (divisorsPow16Const * Real.sqrt (Real.sqrt (n : ℝ))) /
            ((n : ℝ) * (Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)))) := by
          rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
          exact div_le_div_of_nonneg_right h3 (by positivity)
      _ = divisorsPow16Const / ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) := by
          field_simp [hn_pos.ne', hss_pos.ne']
  let K := Nat.log 2 M + 1
  let Sh (j : ℕ) : Finset ℕ := (Finset.Icc 1 M).filter (fun n => 2 ^ j ≤ n ∧ n < 2 * 2 ^ j)
  have hcov : Finset.Icc 1 M ⊆ (Finset.range K).biUnion Sh := by
    intro n hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    let j := Nat.log 2 n
    have hj_lt : j < K := Nat.lt_succ_of_le (Nat.log_mono_right hnM)
    have hhi : n < 2 * 2 ^ j := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      rwa [pow_succ, mul_comm] at this
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨hn, Nat.pow_log_le_self 2 (by omega), hhi⟩⟩
  have hsh : ∀ j ∈ Finset.range K,
      (∑ n ∈ Sh j, divisorsPow16Const / ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))) ≤
        2 * divisorsPow16Const * ((8 / 9 : ℝ) ^ j) := by
    intro j _
    have hsub : Sh j ⊆ Finset.Ico (2 ^ j) (2 * 2 ^ j) := fun n hn =>
      Finset.mem_Ico.mpr (Finset.mem_filter.mp hn).2
    have hcard : ((Sh j).card : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
      have hc : (Sh j).card ≤ 2 * 2 ^ j :=
        (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      have hcr : ((Sh j).card : ℝ) ≤ ((2 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hc
      push_cast at hcr; exact hcr
    have h98 : ((9 / 8 : ℝ) ^ j) ≤ Real.sqrt (Real.sqrt ((2 : ℝ) ^ j)) := by
      have h4 : ((9 / 8 : ℝ) ^ j) ^ 4 ≤ (Real.sqrt (Real.sqrt ((2 : ℝ) ^ j))) ^ 4 := by
        have hss : (Real.sqrt (Real.sqrt ((2 : ℝ) ^ j))) ^ 4 = (2 : ℝ) ^ j := by
          have h1 : (Real.sqrt (Real.sqrt ((2 : ℝ) ^ j))) ^ 2 = Real.sqrt ((2 : ℝ) ^ j) :=
            Real.sq_sqrt (Real.sqrt_nonneg _)
          calc (Real.sqrt (Real.sqrt ((2 : ℝ) ^ j))) ^ 4
              = ((Real.sqrt (Real.sqrt ((2 : ℝ) ^ j))) ^ 2) ^ 2 := by ring
            _ = (Real.sqrt ((2 : ℝ) ^ j)) ^ 2 := by rw [h1]
            _ = (2 : ℝ) ^ j := Real.sq_sqrt (by positivity)
        rw [hss, ← pow_mul, mul_comm j 4, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : (9 / 8 : ℝ) ^ 4 ≤ 2) j
      exact hstep4 _ _ (by positivity) (by positivity) h4
    have hpt_sh : ∀ n ∈ Sh j,
        divisorsPow16Const / ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) ≤
          divisorsPow16Const / ((2 : ℝ) ^ j * ((9 / 8 : ℝ) ^ j)) := by
      intro n hn
      have hlo : (2 : ℝ) ^ j ≤ (n : ℝ) := by
        have hc : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hn).2.1
        push_cast at hc; exact hc
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul hlo (h98.trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlo)))
          (by positivity) (Nat.cast_nonneg n))
    calc (∑ n ∈ Sh j, divisorsPow16Const / ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))))
        ≤ ∑ _n ∈ Sh j, divisorsPow16Const / ((2 : ℝ) ^ j * ((9 / 8 : ℝ) ^ j)) :=
          Finset.sum_le_sum hpt_sh
      _ = ((Sh j).card : ℝ) * (divisorsPow16Const / ((2 : ℝ) ^ j * ((9 / 8 : ℝ) ^ j))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (2 : ℝ) ^ j) * (divisorsPow16Const / ((2 : ℝ) ^ j * ((9 / 8 : ℝ) ^ j))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * divisorsPow16Const * ((8 / 9 : ℝ) ^ j) := by
          have h2_ne : ((2 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
          have h98_ne : ((9 / 8 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
          field_simp [h2_ne, h98_ne]
          rw [← mul_pow]; norm_num
  have hgeom : (∑ j ∈ Finset.range K, ((8 / 9 : ℝ) ^ j)) ≤ 9 := by
    have hid : ∀ m : ℕ, (1 / 9 : ℝ) * (∑ j ∈ Finset.range m, ((8 / 9 : ℝ) ^ j)) =
        1 - (8 / 9 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]; ring
    have h1 := hid K
    have hnn : (0 : ℝ) ≤ (8 / 9 : ℝ) ^ K := by positivity
    linarith
  calc (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) ^ 3) / ((n : ℝ) * Real.sqrt (n : ℝ)))
      ≤ ∑ n ∈ Finset.Icc 1 M, divisorsPow16Const / ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ n ∈ (Finset.range K).biUnion Sh,
          divisorsPow16Const / ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    _ ≤ ∑ j ∈ Finset.range K,
          ∑ n ∈ Sh j, divisorsPow16Const / ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) :=
        sum_biUnion_nonneg_le _ _ _ fun _ => by positivity
    _ ≤ ∑ j ∈ Finset.range K, (2 * divisorsPow16Const * ((8 / 9 : ℝ) ^ j)) :=
        Finset.sum_le_sum hsh
    _ = (2 * divisorsPow16Const) * (∑ j ∈ Finset.range K, ((8 / 9 : ℝ) ^ j)) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * divisorsPow16Const) * 9 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 18 * divisorsPow16Const := by ring

private def dyadicXZShell (X₀ Z₀ : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let X_set := (intBox2 (2 * X₀)).filter fun x =>
    IsCanon2 x ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀
  let Z_set := (intBox2 (2 * Z₀)).filter fun z =>
    IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2) ∧ Z₀ ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 * Z₀
  X_set ×ˢ Z_set

private lemma sQuad_natAbs_le_sixteen {X₀ Z₀ : ℕ} {x z : ℤ × ℤ}
    (hx : MaxNorm2 x < 2 * X₀) (hz : MaxNorm2 z < 2 * Z₀) :
    (sQuad z x).natAbs ≤ 16 * X₀ ^ 2 * Z₀ := by
  unfold sQuad
  calc (z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2).natAbs
      ≤ (z.2 * x.1 ^ 2).natAbs + (z.1 * x.2 ^ 2).natAbs := Int.natAbs_sub_le _ _
    _ = z.2.natAbs * x.1.natAbs ^ 2 + z.1.natAbs * x.2.natAbs ^ 2 := by
        simp [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ MaxNorm2 z * (MaxNorm2 x) ^ 2 + MaxNorm2 z * (MaxNorm2 x) ^ 2 :=
        Nat.add_le_add
          (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_left (le_max_left _ _) 2))
          (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (le_max_right _ _) 2))
    _ = 2 * (MaxNorm2 x) ^ 2 * MaxNorm2 z := by ring
    _ ≤ 2 * (2 * X₀) ^ 2 * (2 * Z₀) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hx.le 2)) hz.le
    _ = 16 * X₀ ^ 2 * Z₀ := by ring

private lemma small_divisor_le_seven_sq {S M P : ℕ}
    (hS : S ≤ 16 * M ^ 3) (hP : P ^ 3 ≤ S ^ 2) :
    P ≤ 7 * M ^ 2 := by
  by_cases hM0 : M = 0
  · subst hM0
    have hS0 : S = 0 := by omega
    subst hS0
    have hP3 : P ^ 3 = 0 := by simpa using hP
    exact Nat.le_zero.mpr (eq_zero_of_pow_eq_zero hP3)
  · have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM0
    have hS2 : S ^ 2 < (7 * M ^ 2) ^ 3 := by
      calc S ^ 2 ≤ (16 * M ^ 3) ^ 2 := Nat.pow_le_pow_left hS 2
        _ = 256 * M ^ 6 := by ring
        _ < 343 * M ^ 6 := Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pow_pos hM_pos)
        _ = (7 * M ^ 2) ^ 3 := by ring
    have hP_lt : P < 7 * M ^ 2 := by
      by_contra hge
      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 3
      omega
    exact hP_lt.le

private lemma sum_tau3_sQuad_dyadic_le_of_x_le_z {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X₀ Z₀ : ℕ} (hX₀ : 1 ≤ X₀) (hZ₀ : 1 ≤ Z₀) (hXZ : X₀ ≤ Z₀) (hZ_hi : Z₀ ≤ Nat.floor B) :
    (∑ xz ∈ dyadicXZShell X₀ Z₀,
      ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
    (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  let R := 7 * Z₀ ^ 2
  have hR1 : 1 ≤ R := by dsimp [R]; nlinarith
  have hR_le : (R : ℝ) ≤ 7 * B ^ 2 := by
    have hZr : (Z₀ : ℝ) ≤ B :=
      (by exact_mod_cast hZ_hi : (Z₀ : ℝ) ≤ (Nat.floor B : ℝ)).trans (Nat.floor_le hB_pos.le)
    dsimp [R]; push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Z₀) hZr 2) (by norm_num)
  let X_set := (intBox2 (2 * X₀)).filter fun x =>
    IsCanon2 x ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀
  let Z_set := (intBox2 (2 * Z₀)).filter fun z =>
    IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2) ∧ Z₀ ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 * Z₀
  have hpt : ∀ xz ∈ dyadicXZShell X₀ Z₀,
      ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ) ≤
        3 * ∑ P ∈ Finset.Icc 1 R,
          if (P : ℤ) ∣ sQuad xz.2 xz.1 then (P.divisors.card : ℝ) else 0 := by
    intro xz hxz
    obtain ⟨hx_m, hz_m⟩ := Finset.mem_product.mp hxz
    obtain ⟨_, hx, _, hx_hi⟩ := Finset.mem_filter.mp hx_m
    obtain ⟨_, _, hnsq, _, hz_hi⟩ := Finset.mem_filter.mp hz_m
    set S := (sQuad xz.2 xz.1).natAbs
    have hS1 : 1 ≤ S := Int.natAbs_pos.mpr (sQuad_ne_zero_of_not_isSquare hx.ne_zero hnsq)
    have hS_le : S ≤ 16 * Z₀ ^ 3 :=
      (sQuad_natAbs_le_sixteen hx_hi hz_hi).trans
        (by calc 16 * X₀ ^ 2 * Z₀ ≤ 16 * Z₀ ^ 2 * Z₀ :=
              Nat.mul_le_mul_right Z₀ (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hXZ 2))
            _ = 16 * Z₀ ^ 3 := by ring)
    have h3 := sum_divisors_card_divisors_le hS1
    let P_filt : Finset ℕ := (Finset.Icc 1 R).filter (fun P : ℕ => (P : ℤ) ∣ sQuad xz.2 xz.1)
    have hsub : S.divisors.filter (fun P => P ^ 3 ≤ S ^ 2) ⊆ P_filt := by
      intro P hP
      obtain ⟨hPd, hP3⟩ := Finset.mem_filter.mp hP
      have hdvd : P ∣ S := (Nat.mem_divisors.mp hPd).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hS1,
          small_divisor_le_seven_sq hS_le hP3⟩,
         Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hdvd)⟩
    have hnat : (∑ m ∈ S.divisors, m.divisors.card) ≤ 3 * ∑ P ∈ P_filt, P.divisors.card :=
      h3.trans (Nat.mul_le_mul_left 3 (Finset.sum_le_sum_of_subset hsub))
    have hnat_r : ((∑ m ∈ S.divisors, m.divisors.card : ℕ) : ℝ) ≤
        ((3 * ∑ P ∈ P_filt, P.divisors.card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    calc ((∑ m ∈ S.divisors, m.divisors.card : ℕ) : ℝ)
        ≤ 3 * ∑ P ∈ P_filt, (P.divisors.card : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using hnat_r
      _ = 3 * ∑ P ∈ Finset.Icc 1 R,
            if (P : ℤ) ∣ sQuad xz.2 xz.1 then (P.divisors.card : ℝ) else 0 := by
          dsimp [P_filt]; rw [← Finset.sum_filter]
  have hZ_fib_le : ∀ P ∈ Finset.Icc 1 R, ∀ x ∈ X_set,
      ((Z_set.filter (fun z => (P : ℤ) ∣ sQuad z x)).card : ℝ) ≤
        (62 * (Z₀ : ℝ) ^ 2) / (P : ℝ) := by
    intro P hP x hx_m
    obtain ⟨hP1, hPR⟩ := Finset.mem_Icc.mp hP
    obtain ⟨_, hx, _, _⟩ := Finset.mem_filter.mp hx_m
    let L : Set (ℤ × ℤ) := { z | (P : ℤ) ∣ sQuad z x }
    have hsub : Z_set.filter (fun z => (P : ℤ) ∣ sQuad z x) ⊆
        (intRect2 (2 * Z₀) (2 * Z₀)).filter (fun z => z ∈ L ∧ Int.gcd z.1 z.2 = 1) := by
      intro z hz
      obtain ⟨hz_s, hdvd⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz_box, hzc, _, _, _⟩ := Finset.mem_filter.mp hz_s
      have hmax := mem_intBox2_iff.mp hz_box
      exact Finset.mem_filter.mpr
        ⟨mem_intRect2_iff.mpr ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩,
         hdvd, hzc.1⟩
    have hrect := card_prim_sublattice_rect_le (L := L) (W₁ := 2 * Z₀) (W₂ := 2 * Z₀)
      (by omega) (by omega) hP1 (by simp [L, sQuad])
      (fun {u w} hu hw => by
        show (P : ℤ) ∣ sQuad (u.1 + w.1, u.2 + w.2) x
        have : sQuad (u.1 + w.1, u.2 + w.2) x = sQuad u x + sQuad w x := by
          unfold sQuad; dsimp; ring
        rw [this]; exact dvd_add hu hw)
      (fun {u w} hu hw => by
        show (P : ℤ) ∣ sQuad (u.1 - w.1, u.2 - w.2) x
        have : sQuad (u.1 - w.1, u.2 - w.2) x = sQuad u x - sQuad w x := by
          unfold sQuad; dsimp; ring
        rw [this]; exact dvd_sub hu hw)
      (fun {u w} hu hw => sQuad_sublattice_det_dvd hx.1 hu hw)
    have hc_nat : (Z_set.filter (fun z => (P : ℤ) ∣ sQuad z x)).card ≤
        (48 * Z₀ ^ 2) / P + 2 :=
      (Finset.card_le_card hsub).trans
        (by rw [show 12 * (2 * Z₀) * (2 * Z₀) = 48 * Z₀ ^ 2 by ring] at hrect; convert hrect)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
    have hP_le_r : (P : ℝ) ≤ 7 * (Z₀ : ℝ) ^ 2 := by
      have : (P : ℝ) ≤ (R : ℝ) := by exact_mod_cast hPR
      dsimp [R] at this; push_cast at this; exact this
    have hdiv_r : (((48 * Z₀ ^ 2) / P : ℕ) : ℝ) ≤ (48 * (Z₀ : ℝ) ^ 2) / (P : ℝ) := by
      rw [le_div_iff₀ hP_pos]
      have : ((48 * Z₀ ^ 2) / P) * P ≤ 48 * Z₀ ^ 2 := Nat.div_mul_le_self _ _
      exact_mod_cast this
    have h2_le : (2 : ℝ) ≤ (14 * (Z₀ : ℝ) ^ 2) / (P : ℝ) := by
      rw [le_div_iff₀ hP_pos]; linarith
    calc ((Z_set.filter (fun z => (P : ℤ) ∣ sQuad z x)).card : ℝ)
        ≤ (((48 * Z₀ ^ 2) / P : ℕ) : ℝ) + 2 := by exact_mod_cast hc_nat
      _ ≤ (48 * (Z₀ : ℝ) ^ 2) / (P : ℝ) + (14 * (Z₀ : ℝ) ^ 2) / (P : ℝ) :=
          add_le_add hdiv_r h2_le
      _ = (62 * (Z₀ : ℝ) ^ 2) / (P : ℝ) := by ring
  have hX_card : (X_set.card : ℝ) ≤ 36 * (X₀ : ℝ) ^ 2 := by
    have h1 : X_set.card ≤ (intBox2 (2 * X₀)).card := Finset.card_filter_le _ _
    have h2 : (intBox2 (2 * X₀)).card ≤ 9 * (2 * X₀) ^ 2 := card_intBox2_le_nine_sq (by omega)
    have h3 : X_set.card ≤ 36 * X₀ ^ 2 := by nlinarith
    exact_mod_cast h3
  have hP_sum : (∑ P ∈ Finset.Icc 1 R, (P.divisors.card : ℝ) / (P : ℝ)) ≤
      49 * (Real.log B) ^ 2 := by
    calc (∑ P ∈ Finset.Icc 1 R, (P.divisors.card : ℝ) / (P : ℝ))
        ≤ ((Nat.log 2 R + 1 : ℕ) : ℝ) ^ 2 := sum_divisors_div_Icc_le_local hR1
      _ ≤ (7 * Real.log B) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (nat_log2_add_one_le_seven_log hB hR_le) 2
      _ = 49 * (Real.log B) ^ 2 := by ring
  have hswap :
      (∑ xz ∈ dyadicXZShell X₀ Z₀,
        ∑ P ∈ Finset.Icc 1 R,
          if (P : ℤ) ∣ sQuad xz.2 xz.1 then (P.divisors.card : ℝ) else 0) =
      ∑ P ∈ Finset.Icc 1 R,
        (P.divisors.card : ℝ) *
          (∑ x ∈ X_set, ((Z_set.filter (fun z => (P : ℤ) ∣ sQuad z x)).card : ℝ)) := by
    change (∑ xz ∈ X_set ×ˢ Z_set, _) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hC1 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hL_pow : (Real.log B) ^ 2 ≤ (Real.log B) ^ 8 := by
    have h1 : (1 : ℝ) ≤ Real.log B := by linarith
    calc (Real.log B) ^ 2 = (Real.log B) ^ 2 * 1 := by ring
      _ ≤ (Real.log B) ^ 2 * (Real.log B) ^ 6 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (by positivity)
      _ = (Real.log B) ^ 8 := by ring
  calc (∑ xz ∈ dyadicXZShell X₀ Z₀,
          ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ))
      ≤ ∑ xz ∈ dyadicXZShell X₀ Z₀,
          (3 * ∑ P ∈ Finset.Icc 1 R,
            if (P : ℤ) ∣ sQuad xz.2 xz.1 then (P.divisors.card : ℝ) else 0) :=
        Finset.sum_le_sum hpt
    _ = 3 * ∑ P ∈ Finset.Icc 1 R,
          (P.divisors.card : ℝ) *
            (∑ x ∈ X_set, ((Z_set.filter (fun z => (P : ℤ) ∣ sQuad z x)).card : ℝ)) := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ 3 * ∑ P ∈ Finset.Icc 1 R,
          (P.divisors.card : ℝ) *
            (∑ _x ∈ X_set, (62 * (Z₀ : ℝ) ^ 2) / (P : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun P hP =>
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x hx => hZ_fib_le P hP x hx) (by positivity))
          (by norm_num)
    _ ≤ 3 * ∑ P ∈ Finset.Icc 1 R,
          (P.divisors.card : ℝ) * ((36 * (X₀ : ℝ) ^ 2) * ((62 * (Z₀ : ℝ) ^ 2) / (P : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => ?_) (by norm_num)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hX_card (by positivity)) (by positivity)
    _ = (6696 * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) *
          (∑ P ∈ Finset.Icc 1 R, (P.divisors.card : ℝ) / (P : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => by ring
    _ ≤ (6696 * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) * (49 * (Real.log B) ^ 2) :=
        mul_le_mul_of_nonneg_left hP_sum (by positivity)
    _ = 328104 * 1 * (Real.log B) ^ 2 * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by ring
    _ ≤ (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
          ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (by norm_num) hC1 zero_le_one (by norm_num))
            hL_pow (by positivity) (by positivity))
          (by positivity)

private lemma wGood_le_divisors_div (zz : ℤ) {g : ℕ} (hg : 1 ≤ g) :
    wGood zz g ≤ (g.divisors.card : ℝ) / (g : ℝ) := by
  unfold wGood
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg g)
  calc ((∑ u ∈ g.divisors, chiZ zz u : ℤ) : ℝ)
      = ∑ u ∈ g.divisors, (chiZ zz u : ℝ) := by push_cast; rfl
    _ ≤ ∑ _u ∈ g.divisors, (1 : ℝ) :=
        Finset.sum_le_sum fun u _ => (le_abs_self _).trans (abs_chiZ_le_one zz u)
    _ = (g.divisors.card : ℝ) := by simp
    _ = _ := by have _ := hg; rfl

private lemma sum_P_wBad_wGood_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X₀ Z₀ : ℕ} (hX₀ : 1 ≤ X₀) (_hZ₀ : 1 ≤ Z₀) (hX_hi : X₀ ≤ Nat.floor B)
    {z : ℤ × ℤ} (hz : z ∈ zHalfSet Z₀) :
    let R := 7 * X₀ ^ 2
    let N_z := (z.1 * z.2).natAbs
    (∑ P ∈ Finset.Icc 1 R,
      (P.divisors.card : ℝ) *
        (wBad N_z (eBad (2 * N_z) P) * wGood (z.1 * z.2) (eGood (2 * N_z) P))) ≤
    (2401 : ℝ) ^ 2 * (Real.log B) ^ 8 *
      (∑ g_z ∈ Finset.Icc 1 (4 * Z₀ ^ 2),
        if g_z ∣ (z.1 * z.2).natAbs then ((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ)
        else 0) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  let R := 7 * X₀ ^ 2
  have hR1 : 1 ≤ R := by dsimp [R]; nlinarith
  have hR_le : (R : ℝ) ≤ 7 * B ^ 2 := by
    have hXr : (X₀ : ℝ) ≤ B :=
      (by exact_mod_cast hX_hi : (X₀ : ℝ) ≤ (Nat.floor B : ℝ)).trans (Nat.floor_le hB_pos.le)
    dsimp [R]; push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg X₀) hXr 2) (by norm_num)
  obtain ⟨hz_box, _, hz1, hz2, _, _, _, _⟩ := Finset.mem_filter.mp hz
  let N_z := (z.1 * z.2).natAbs
  have hNz1 : 1 ≤ N_z := Int.natAbs_pos.mpr (mul_ne_zero hz1 hz2)
  have hNz_hi : N_z ≤ 4 * Z₀ ^ 2 := by
    have hmax := mem_intBox2_iff.mp hz_box
    have h1 : z.1.natAbs ≤ 2 * Z₀ := (le_max_left _ _).trans hmax
    have h2 : z.2.natAbs ≤ 2 * Z₀ := (le_max_right _ _).trans hmax
    rw [show N_z = z.1.natAbs * z.2.natAbs from Int.natAbs_mul z.1 z.2]
    nlinarith
  let S_R := Finset.Icc 1 R
  let phi (P : ℕ) : ℕ × ℕ := (eBad (2 * N_z) P, eGood (2 * N_z) P)
  have hphi_inj : Set.InjOn phi (S_R : Set ℕ) := by
    intro P₁ h1 P₂ h2 heq
    have hP1 : 1 ≤ P₁ := (Finset.mem_Icc.mp (Finset.mem_coe.mp h1)).1
    have hP2 : 1 ≤ P₂ := (Finset.mem_Icc.mp (Finset.mem_coe.mp h2)).1
    calc P₁ = (phi P₁).1 * (phi P₁).2 := (eBad_mul_eGood hP1).symm
      _ = (phi P₂).1 * (phi P₂).2 := by rw [heq]
      _ = P₂ := eBad_mul_eGood hP2
  have hphi_sub : S_R.image phi ⊆ S_R ×ˢ S_R := by
    intro bg hbg
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hbg
    obtain ⟨hP1, hPR⟩ := Finset.mem_Icc.mp hP
    have hmul : eBad (2 * N_z) P * eGood (2 * N_z) P = P := eBad_mul_eGood hP1
    have hb1 : 1 ≤ eBad (2 * N_z) P := eBad_pos _ _
    have hg1 : 1 ≤ eGood (2 * N_z) P := eGood_pos _ _
    have hbR : eBad (2 * N_z) P ≤ R :=
      (Nat.le_of_dvd hP1 ⟨eGood (2 * N_z) P, hmul.symm⟩).trans hPR
    have hgR : eGood (2 * N_z) P ≤ R :=
      (Nat.le_of_dvd hP1 ⟨eBad (2 * N_z) P, by rw [mul_comm]; exact hmul.symm⟩).trans hPR
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hbR⟩, Finset.mem_Icc.mpr ⟨hg1, hgR⟩⟩
  let fB (b : ℕ) : ℝ := (b.divisors.card : ℝ) * wBad N_z b
  let fG (g : ℕ) : ℝ := (g.divisors.card : ℝ) * wGood (z.1 * z.2) g
  have hstep1 :
      (∑ P ∈ S_R, (P.divisors.card : ℝ) *
        (wBad N_z (eBad (2 * N_z) P) * wGood (z.1 * z.2) (eGood (2 * N_z) P))) ≤
      (∑ b ∈ S_R, fB b) * (∑ g ∈ S_R, fG g) := by
    calc (∑ P ∈ S_R, (P.divisors.card : ℝ) *
            (wBad N_z (eBad (2 * N_z) P) * wGood (z.1 * z.2) (eGood (2 * N_z) P)))
        ≤ ∑ P ∈ S_R, fB (phi P).1 * fG (phi P).2 := by
          refine Finset.sum_le_sum fun P hP => ?_
          have hP1 : 1 ≤ P := (Finset.mem_Icc.mp hP).1
          have hmul : (phi P).1 * (phi P).2 = P := eBad_mul_eGood hP1
          have htau : (P.divisors.card : ℝ) ≤
              ((phi P).1.divisors.card : ℝ) * ((phi P).2.divisors.card : ℝ) := by
            conv_lhs => rw [← hmul]
            exact_mod_cast card_divisors_mul_le (phi P).1 (phi P).2
          have hw_nn : 0 ≤ wBad N_z (phi P).1 * wGood (z.1 * z.2) (phi P).2 :=
            mul_nonneg (wBad_nonneg _ _) (wGood_nonneg _ (eGood_pos _ _))
          calc (P.divisors.card : ℝ) * (wBad N_z (phi P).1 * wGood (z.1 * z.2) (phi P).2)
              ≤ (((phi P).1.divisors.card : ℝ) * ((phi P).2.divisors.card : ℝ)) *
                  (wBad N_z (phi P).1 * wGood (z.1 * z.2) (phi P).2) :=
                mul_le_mul_of_nonneg_right htau hw_nn
            _ = fB (phi P).1 * fG (phi P).2 := by dsimp [fB, fG]; ring
      _ = ∑ bg ∈ S_R.image phi, fB bg.1 * fG bg.2 :=
          (Finset.sum_image (f := fun bg : ℕ × ℕ => fB bg.1 * fG bg.2) hphi_inj).symm
      _ ≤ ∑ bg ∈ S_R ×ˢ S_R, fB bg.1 * fG bg.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hphi_sub fun bg hbg _ =>
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (wBad_nonneg _ _))
              (mul_nonneg (Nat.cast_nonneg _)
                (wGood_nonneg _ (Finset.mem_Icc.mp (Finset.mem_product.mp hbg).2).1))
      _ = (∑ b ∈ S_R, fB b) * (∑ g ∈ S_R, fG g) :=
          (fun (A B : Finset ℕ) (u v : ℕ → ℝ) => by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']) S_R S_R fB fG
  have hsq_R : (∑ n ∈ S_R, ((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) ≤
      2401 * (Real.log B) ^ 4 := by
    calc (∑ n ∈ S_R, ((n.divisors.card : ℝ) ^ 2) / (n : ℝ))
        ≤ ((Nat.log 2 R + 1 : ℕ) : ℝ) ^ 4 := sum_divisors_sq_div_Icc_le_local hR1
      _ ≤ (7 * Real.log B) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (nat_log2_add_one_le_seven_log hB hR_le) 4
      _ = 2401 * (Real.log B) ^ 4 := by ring
  have hG_le : (∑ g ∈ S_R, fG g) ≤ 2401 * (Real.log B) ^ 4 := by
    refine (Finset.sum_le_sum fun g hg => ?_).trans hsq_R
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    calc fG g ≤ (g.divisors.card : ℝ) * ((g.divisors.card : ℝ) / (g : ℝ)) :=
          mul_le_mul_of_nonneg_left (wGood_le_divisors_div _ hg1) (Nat.cast_nonneg _)
      _ = ((g.divisors.card : ℝ) ^ 2) / (g : ℝ) := by ring
  let G_z := (Finset.Icc 1 (4 * Z₀ ^ 2)).filter (fun g_z => g_z ∣ N_z)
  let psi (b : ℕ) : ℕ × ℕ := (Nat.gcd b N_z, b / Nat.gcd b N_z)
  have hpsi_inj : Set.InjOn psi (S_R : Set ℕ) := by
    intro b₁ _ b₂ _ heq
    have hd1 : (psi b₁).1 * (psi b₁).2 = b₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ N_z)
    have hd2 : (psi b₂).1 * (psi b₂).2 = b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left b₂ N_z)
    calc b₁ = (psi b₁).1 * (psi b₁).2 := hd1.symm
      _ = (psi b₂).1 * (psi b₂).2 := by rw [heq]
      _ = b₂ := hd2
  have hpsi_sub : S_R.image psi ⊆ G_z ×ˢ S_R := by
    intro gb hgb
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hgb
    obtain ⟨hb1, hbR⟩ := Finset.mem_Icc.mp hb
    have hg_pos : 1 ≤ Nat.gcd b N_z := Nat.gcd_pos_of_pos_left N_z hb1
    have hg_dvd : Nat.gcd b N_z ∣ N_z := Nat.gcd_dvd_right b N_z
    have hg_hi : Nat.gcd b N_z ≤ 4 * Z₀ ^ 2 := (Nat.le_of_dvd hNz1 hg_dvd).trans hNz_hi
    have hq_pos : 1 ≤ b / Nat.gcd b N_z :=
      Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_left b N_z)) hg_pos
    have hq_hi : b / Nat.gcd b N_z ≤ R := (Nat.div_le_self _ _).trans hbR
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_hi⟩, hg_dvd⟩,
       Finset.mem_Icc.mpr ⟨hq_pos, hq_hi⟩⟩
  let h1_fn (g_z : ℕ) : ℝ := ((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ)
  let h2_fn (b' : ℕ) : ℝ := ((b'.divisors.card : ℝ) ^ 2) / (b' : ℝ)
  have hB_le :
      (∑ b ∈ S_R, fB b) ≤
        2401 * (Real.log B) ^ 4 *
          (∑ g_z ∈ Finset.Icc 1 (4 * Z₀ ^ 2),
            if g_z ∣ N_z then ((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ) else 0) := by
    have hpt_b : ∀ b ∈ S_R, fB b ≤ h1_fn (psi b).1 * h2_fn (psi b).2 := by
      intro b hb
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      set g_z := Nat.gcd b N_z
      set b' := b / g_z
      have hgz1 : 1 ≤ g_z := Nat.gcd_pos_of_pos_left N_z hb1
      have hmul : g_z * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b N_z)
      have hb'1 : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_left b N_z)) hgz1
      have hgz_r : (0 : ℝ) < (g_z : ℝ) := by exact_mod_cast hgz1
      have hsgz : 0 < Real.sqrt (g_z : ℝ) := Real.sqrt_pos.mpr hgz_r
      have hb'_r : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast hb'1
      have htau : (b.divisors.card : ℝ) ≤ (g_z.divisors.card : ℝ) * (b'.divisors.card : ℝ) := by
        conv_lhs => rw [← hmul]
        exact_mod_cast card_divisors_mul_le g_z b'
      have htau_sq : ((b.divisors.card : ℝ) ^ 2) ≤
          ((g_z.divisors.card : ℝ) ^ 2) * ((b'.divisors.card : ℝ) ^ 2) := by
        calc ((b.divisors.card : ℝ) ^ 2)
            ≤ ((g_z.divisors.card : ℝ) * (b'.divisors.card : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) htau 2
          _ = ((g_z.divisors.card : ℝ) ^ 2) * ((b'.divisors.card : ℝ) ^ 2) := by ring
      have hb_cast : (b : ℝ) = (Real.sqrt (g_z : ℝ)) ^ 2 * (b' : ℝ) := by
        rw [Real.sq_sqrt hgz_r.le, ← hmul, Nat.cast_mul]
      dsimp [fB, wBad, h1_fn, h2_fn, psi]
      change (b.divisors.card : ℝ) * (((b.divisors.card : ℝ) * Real.sqrt (g_z : ℝ)) / (b : ℝ)) ≤
        (((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ)) *
          (((b'.divisors.card : ℝ) ^ 2) / (b' : ℝ))
      calc (b.divisors.card : ℝ) * (((b.divisors.card : ℝ) * Real.sqrt (g_z : ℝ)) / (b : ℝ))
          = (((b.divisors.card : ℝ) ^ 2) * Real.sqrt (g_z : ℝ)) / (b : ℝ) := by ring
        _ ≤ ((((g_z.divisors.card : ℝ) ^ 2) * ((b'.divisors.card : ℝ) ^ 2)) *
              Real.sqrt (g_z : ℝ)) / (b : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htau_sq hsgz.le)
              (Nat.cast_nonneg b)
        _ = (((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ)) *
              (((b'.divisors.card : ℝ) ^ 2) / (b' : ℝ)) := by
            rw [hb_cast]; field_simp [hsgz.ne', hb'_r.ne']
    calc (∑ b ∈ S_R, fB b)
        ≤ ∑ b ∈ S_R, h1_fn (psi b).1 * h2_fn (psi b).2 := Finset.sum_le_sum hpt_b
      _ = ∑ gb ∈ S_R.image psi, h1_fn gb.1 * h2_fn gb.2 :=
          (Finset.sum_image (f := fun gb : ℕ × ℕ => h1_fn gb.1 * h2_fn gb.2) hpsi_inj).symm
      _ ≤ ∑ gb ∈ G_z ×ˢ S_R, h1_fn gb.1 * h2_fn gb.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hpsi_sub fun _ _ _ => by
            dsimp [h1_fn, h2_fn]; positivity
      _ = (∑ g_z ∈ G_z, h1_fn g_z) * (∑ b' ∈ S_R, h2_fn b') :=
          (fun (A B : Finset ℕ) (u v : ℕ → ℝ) => by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']) G_z S_R h1_fn h2_fn
      _ ≤ (∑ g_z ∈ G_z, h1_fn g_z) * (2401 * (Real.log B) ^ 4) :=
          mul_le_mul_of_nonneg_left hsq_R
            (Finset.sum_nonneg fun _ _ => by dsimp [h1_fn]; positivity)
      _ = 2401 * (Real.log B) ^ 4 *
            (∑ g_z ∈ Finset.Icc 1 (4 * Z₀ ^ 2),
              if g_z ∣ N_z then ((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ) else 0) := by
          rw [← Finset.sum_filter]; dsimp [G_z, h1_fn]; ring
  calc (∑ P ∈ S_R, (P.divisors.card : ℝ) *
          (wBad N_z (eBad (2 * N_z) P) * wGood (z.1 * z.2) (eGood (2 * N_z) P)))
      ≤ (∑ b ∈ S_R, fB b) * (∑ g ∈ S_R, fG g) := hstep1
    _ ≤ (2401 * (Real.log B) ^ 4 *
          (∑ g_z ∈ Finset.Icc 1 (4 * Z₀ ^ 2),
            if g_z ∣ N_z then ((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ) else 0)) *
        (2401 * (Real.log B) ^ 4) :=
        mul_le_mul hB_le hG_le
          (Finset.sum_nonneg fun g hg =>
            mul_nonneg (Nat.cast_nonneg _) (wGood_nonneg _ (Finset.mem_Icc.mp hg).1))
          (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
    _ = (2401 : ℝ) ^ 2 * (Real.log B) ^ 8 *
          (∑ g_z ∈ Finset.Icc 1 (4 * Z₀ ^ 2),
            if g_z ∣ N_z then ((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ) else 0) := by
        ring

private lemma sum_tau3_sQuad_dyadic_le_of_z_lt_x {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X₀ Z₀ : ℕ} (hX₀ : 1 ≤ X₀) (hZ₀ : 1 ≤ Z₀) (hZX : Z₀ ≤ X₀) (hX_hi : X₀ ≤ Nat.floor B) :
    (∑ xz ∈ dyadicXZShell X₀ Z₀,
      ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
    (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  let R := 7 * X₀ ^ 2
  let E₀ := 2 * X₀ ^ 2
  let A₀ := 2 * Z₀
  have hR1 : 1 ≤ R := by dsimp [R]; nlinarith
  have hE₀1 : 1 ≤ E₀ := by dsimp [E₀]; nlinarith
  have hA₀1 : 1 ≤ A₀ := by dsimp [A₀]; omega
  have hR_le : (R : ℝ) ≤ 7 * B ^ 2 := by
    have hXr : (X₀ : ℝ) ≤ B :=
      (by exact_mod_cast hX_hi : (X₀ : ℝ) ≤ (Nat.floor B : ℝ)).trans (Nat.floor_le hB_pos.le)
    dsimp [R]; push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg X₀) hXr 2) (by norm_num)
  let X_fib (z : ℤ × ℤ) (P : ℕ) : Finset (ℤ × ℤ) :=
    (intBox2 (2 * X₀)).filter fun x =>
      Int.gcd x.1 x.2 = 1 ∧ (P : ℤ) ∣ sQuad z x ∧ (sQuad z x).natAbs ≤ 4 * E₀ * A₀
  have hto_half :
      (∑ xz ∈ dyadicXZShell X₀ Z₀,
        ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
      6 * ∑ z ∈ zHalfSet Z₀,
        ∑ P ∈ Finset.Icc 1 R, (P.divisors.card : ℝ) * ((X_fib z P).card : ℝ) := by
    let T_all : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
      (dyadicXZShell X₀ Z₀).biUnion fun xz =>
        ((sQuad xz.2 xz.1).natAbs.divisors.filter
          (fun P => P ^ 3 ≤ (sQuad xz.2 xz.1).natAbs ^ 2)).image (fun P => (xz.1, xz.2, P))
    let Half : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
      (zHalfSet Z₀).biUnion fun z =>
        (Finset.Icc 1 R).biUnion fun P =>
          (X_fib z P).image fun x => (x, z, P)
    let swap3 (u : (ℤ × ℤ) × (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × (ℤ × ℤ) × ℕ :=
      ((u.1.2, u.1.1), (u.2.1.2, u.2.1.1), u.2.2)
    have hpt3 :
        (∑ xz ∈ dyadicXZShell X₀ Z₀,
          ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
        3 * ∑ t ∈ T_all, (t.2.2.divisors.card : ℝ) := by
      have hdisj : ∀ a ∈ dyadicXZShell X₀ Z₀, ∀ b ∈ dyadicXZShell X₀ Z₀, a ≠ b →
          Disjoint
            (((sQuad a.2 a.1).natAbs.divisors.filter
              (fun P => P ^ 3 ≤ (sQuad a.2 a.1).natAbs ^ 2)).image (fun P => (a.1, a.2, P)))
            (((sQuad b.2 b.1).natAbs.divisors.filter
              (fun P => P ^ 3 ≤ (sQuad b.2 b.1).natAbs ^ 2)).image (fun P => (b.1, b.2, P))) := by
        intro a _ b _ hne
        rw [Finset.disjoint_left]
        intro t h1 h2
        obtain ⟨P₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨P₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1).symm
      dsimp [T_all]
      rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_le_sum fun xz hxz => ?_
      obtain ⟨hx_m, hz_m⟩ := Finset.mem_product.mp hxz
      obtain ⟨_, hx, _, _⟩ := Finset.mem_filter.mp hx_m
      obtain ⟨_, _, hnsq, _, _⟩ := Finset.mem_filter.mp hz_m
      have hS1 : 1 ≤ (sQuad xz.2 xz.1).natAbs :=
        Int.natAbs_pos.mpr (sQuad_ne_zero_of_not_isSquare hx.ne_zero hnsq)
      rw [Finset.sum_image (fun P₁ _ P₂ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)]
      dsimp only
      exact_mod_cast sum_divisors_card_divisors_le hS1
    have hcov : T_all ⊆ Half.biUnion (fun u => {u, swap3 u}) := by
      intro ⟨x, z, P⟩ ht
      obtain ⟨xz, hxz, ht_img⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨P', hP', heq⟩ := Finset.mem_image.mp ht_img
      rcases Prod.mk.inj heq with ⟨rfl, hyz⟩
      rcases Prod.mk.inj hyz with ⟨rfl, rfl⟩
      obtain ⟨hx_m, hz_m⟩ := Finset.mem_product.mp hxz
      obtain ⟨hx_box, hx_c, _, hx_hi⟩ := Finset.mem_filter.mp hx_m
      obtain ⟨hz_box, hz_c, hnsq, hz_lo, hz_hi⟩ := Finset.mem_filter.mp hz_m
      obtain ⟨hPd, hP3⟩ := Finset.mem_filter.mp hP'
      have hS1 : 1 ≤ (sQuad xz.2 xz.1).natAbs :=
        Int.natAbs_pos.mpr (sQuad_ne_zero_of_not_isSquare hx_c.ne_zero hnsq)
      have hS_4EA : (sQuad xz.2 xz.1).natAbs ≤ 4 * E₀ * A₀ := by
        have := sQuad_natAbs_le_sixteen hx_hi hz_hi
        dsimp [E₀, A₀]; linarith
      have hS_16X : (sQuad xz.2 xz.1).natAbs ≤ 16 * X₀ ^ 3 :=
        (sQuad_natAbs_le_sixteen hx_hi hz_hi).trans
          (by calc 16 * X₀ ^ 2 * Z₀ ≤ 16 * X₀ ^ 2 * X₀ := Nat.mul_le_mul_left _ hZX
              _ = 16 * X₀ ^ 3 := by ring)
      have hPdvd : P' ∣ (sQuad xz.2 xz.1).natAbs := (Nat.mem_divisors.mp hPd).1
      have hP_mem : P' ∈ Finset.Icc 1 R :=
        Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hPdvd hS1,
          small_divisor_le_seven_sq hS_16X hP3⟩
      have hP_z : (P' : ℤ) ∣ sQuad xz.2 xz.1 := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hPdvd)
      have hz1 : xz.2.1 ≠ 0 := fun h0 => hnsq ⟨0, by rw [h0]; ring⟩
      have hz2 : xz.2.2 ≠ 0 := fun h0 => hnsq ⟨0, by rw [h0]; ring⟩
      rcases le_or_gt xz.2.1.natAbs xz.2.2.natAbs with hz_le | hz_gt
      · have hmax_z : MaxNorm2 xz.2 = xz.2.2.natAbs := max_eq_right hz_le
        have hz_half : xz.2 ∈ zHalfSet Z₀ := Finset.mem_filter.mpr
          ⟨hz_box, hz_c.1, hz1, hz2, hnsq, hz_le, hmax_z ▸ hz_lo, hmax_z ▸ hz_hi⟩
        have hx_fib : xz.1 ∈ X_fib xz.2 P' :=
          Finset.mem_filter.mpr ⟨hx_box, hx_c.1, hP_z, hS_4EA⟩
        exact Finset.mem_biUnion.mpr ⟨(xz.1, xz.2, P'),
          Finset.mem_biUnion.mpr ⟨xz.2, hz_half,
            Finset.mem_biUnion.mpr ⟨P', hP_mem, Finset.mem_image.mpr ⟨xz.1, hx_fib, rfl⟩⟩⟩,
          by simp⟩
      · let x' : ℤ × ℤ := (xz.1.2, xz.1.1)
        let z' : ℤ × ℤ := (xz.2.2, xz.2.1)
        have hMx : MaxNorm2 x' = MaxNorm2 xz.1 := max_comm _ _
        have hMz : MaxNorm2 z' = MaxNorm2 xz.2 := max_comm _ _
        have hmax_z' : MaxNorm2 z' = xz.2.1.natAbs := max_eq_right hz_gt.le
        have hs_sw : sQuad z' x' = -sQuad xz.2 xz.1 := by
          dsimp [x', z']; unfold sQuad; dsimp; ring
        have hz'_half : z' ∈ zHalfSet Z₀ := Finset.mem_filter.mpr
          ⟨mem_intBox2_iff.mpr (hMz ▸ mem_intBox2_iff.mp hz_box),
           by dsimp [z']; rw [Int.gcd_comm]; exact hz_c.1,
           hz2, hz1,
           by dsimp [z']; rw [mul_comm]; exact hnsq,
           hz_gt.le,
           by dsimp [z']; rw [← hmax_z', hMz]; exact hz_lo,
           by dsimp [z']; rw [← hmax_z', hMz]; exact hz_hi⟩
        have hx'_fib : x' ∈ X_fib z' P' := Finset.mem_filter.mpr
          ⟨mem_intBox2_iff.mpr (hMx ▸ mem_intBox2_iff.mp hx_box),
           by dsimp [x']; rw [Int.gcd_comm]; exact hx_c.1,
           by rw [hs_sw]; exact dvd_neg.mpr hP_z,
           by rw [hs_sw, Int.natAbs_neg]; exact hS_4EA⟩
        exact Finset.mem_biUnion.mpr ⟨(x', z', P'),
          Finset.mem_biUnion.mpr ⟨z', hz'_half,
            Finset.mem_biUnion.mpr ⟨P', hP_mem, Finset.mem_image.mpr ⟨x', hx'_fib, rfl⟩⟩⟩,
          by simp [swap3, x', z']⟩
    have hHalf_sum :
        (∑ u ∈ Half, (u.2.2.divisors.card : ℝ)) =
          ∑ z ∈ zHalfSet Z₀, ∑ P ∈ Finset.Icc 1 R,
            (P.divisors.card : ℝ) * ((X_fib z P).card : ℝ) := by
      have hd_z : ∀ z₁ ∈ zHalfSet Z₀, ∀ z₂ ∈ zHalfSet Z₀, z₁ ≠ z₂ →
          Disjoint
            ((Finset.Icc 1 R).biUnion fun P => (X_fib z₁ P).image fun x => (x, z₁, P))
            ((Finset.Icc 1 R).biUnion fun P => (X_fib z₂ P).image fun x => (x, z₂, P)) := by
        intro z₁ _ z₂ _ hne
        rw [Finset.disjoint_left]
        intro t h1 h2
        obtain ⟨P₁, _, h1'⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1'
        obtain ⟨P₂, _, h2'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨x₂, _, heq⟩ := Finset.mem_image.mp h2'
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      dsimp [Half]
      rw [Finset.sum_biUnion hd_z]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hd_P : ∀ P₁ ∈ Finset.Icc 1 R, ∀ P₂ ∈ Finset.Icc 1 R, P₁ ≠ P₂ →
          Disjoint ((X_fib z P₁).image fun x => (x, z, P₁))
            ((X_fib z P₂).image fun x => (x, z, P₂)) := by
        intro P₁ _ P₂ _ hne
        rw [Finset.disjoint_left]
        intro t h1 h2
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
      rw [Finset.sum_biUnion hd_P]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_image (fun x₁ _ x₂ _ h => (Prod.mk.inj h).1)]
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hTall_le :
        (∑ t ∈ T_all, (t.2.2.divisors.card : ℝ)) ≤
          2 * ∑ u ∈ Half, (u.2.2.divisors.card : ℝ) := by
      calc (∑ t ∈ T_all, (t.2.2.divisors.card : ℝ))
          ≤ ∑ t ∈ Half.biUnion (fun u => {u, swap3 u}), (t.2.2.divisors.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
        _ ≤ ∑ u ∈ Half, ∑ t ∈ ({u, swap3 u} : Finset _), (t.2.2.divisors.card : ℝ) :=
            sum_biUnion_nonneg_le _ _ _ fun _ => by positivity
        _ ≤ ∑ u ∈ Half, 2 * (u.2.2.divisors.card : ℝ) := by
            refine Finset.sum_le_sum fun u _ => ?_
            by_cases heq : u = swap3 u
            · rw [← heq, Finset.pair_eq_singleton, Finset.sum_singleton]
              have hnn : (0 : ℝ) ≤ (u.2.2.divisors.card : ℝ) := Nat.cast_nonneg _
              linarith
            · rw [Finset.sum_pair heq]; dsimp [swap3]; ring_nf; exact le_rfl
        _ = 2 * ∑ u ∈ Half, (u.2.2.divisors.card : ℝ) := by rw [← Finset.mul_sum]
    calc (∑ xz ∈ dyadicXZShell X₀ Z₀,
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ))
        ≤ 3 * (2 * ∑ u ∈ Half, (u.2.2.divisors.card : ℝ)) :=
          hpt3.trans (mul_le_mul_of_nonneg_left hTall_le (by norm_num))
      _ = 6 * ∑ z ∈ zHalfSet Z₀, ∑ P ∈ Finset.Icc 1 R,
            (P.divisors.card : ℝ) * ((X_fib z P).card : ℝ) := by
          rw [hHalf_sum]; ring
  have hlog_pref :
      9 + 2 * Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) /
        ((E₀ : ℝ) * (A₀ : ℝ))) 1) ≤ 15 := by
    have hX0_ne : (X₀ : ℝ) ≠ 0 := by positivity
    have hZ0_ne : (Z₀ : ℝ) ≠ 0 := by positivity
    have hrat : (32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / ((E₀ : ℝ) * (A₀ : ℝ)) = 8 := by
      dsimp [E₀, A₀]; push_cast; field_simp [hX0_ne, hZ0_ne]; ring
    rw [hrat, max_eq_left (by norm_num : (1 : ℝ) ≤ 8)]
    have h8_exp3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1; linarith
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog8 : Real.log 8 ≤ 3 := by
      calc Real.log 8 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h8_exp3
        _ = 3 := Real.log_exp 3
    linarith
  have hEA : 192 * (E₀ : ℝ) * (A₀ : ℝ) = 768 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) := by
    dsimp [E₀, A₀]; push_cast; ring
  have hpt_zP : ∀ z ∈ zHalfSet Z₀, ∀ P ∈ Finset.Icc 1 R,
      (P.divisors.card : ℝ) * ((X_fib z P).card : ℝ) ≤
        ((11520 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
          ((P.divisors.card : ℝ) *
            (wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P) *
              wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) P))) +
        60 * ((P.divisors.card : ℝ) ^ 2) := by
    intro z hz P hP
    obtain ⟨_, hz_cop, hz1, hz2, _, hz_le, _, hz2_hi⟩ := Finset.mem_filter.mp hz
    have hP1 : 1 ≤ P := (Finset.mem_Icc.mp hP).1
    have hhyp := card_prim_sQuad_dvd_hyperbola_pointwise_le (X₀ := X₀) (Z₀ := Z₀)
      (E₀ := E₀) (A₀ := A₀) (d := P) hz_cop hz1 hz2 hz_le hz2_hi hX₀ hZ₀ hE₀1 hA₀1 hP1
    have hnn_in :
        0 ≤ ((192 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
          wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P) *
          wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) P) +
          4 * (P.divisors.card : ℝ) := by
      have := wBad_nonneg (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P)
      have := wGood_nonneg (z.1 * z.2) (eGood_pos (2 * (z.1 * z.2).natAbs) P)
      positivity
    have hcard_le :
        ((X_fib z P).card : ℝ) ≤
          15 * (((768 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P) *
            wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) P) +
            4 * (P.divisors.card : ℝ)) := by
      have hhyp' :
          ((X_fib z P).card : ℝ) ≤
            (9 + 2 * Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) /
              ((E₀ : ℝ) * (A₀ : ℝ))) 1)) *
            (((192 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P) *
              wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) P) +
            4 * (P.divisors.card : ℝ)) := hhyp
      exact hhyp'.trans (by rw [← hEA]; exact mul_le_mul_of_nonneg_right hlog_pref hnn_in)
    calc (P.divisors.card : ℝ) * ((X_fib z P).card : ℝ)
        ≤ (P.divisors.card : ℝ) *
            (15 * (((768 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P) *
              wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) P) +
              4 * (P.divisors.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _)
      _ = _ := by ring
  let G_box := Finset.Icc (1 : ℕ) (4 * Z₀ ^ 2)
  have hZ_sum_gz :
      (∑ z ∈ zHalfSet Z₀,
        ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
          (∑ g_z ∈ G_box,
            if g_z ∣ (z.1 * z.2).natAbs then ((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ)
            else 0)) ≤
      1152 * divisorsPow16Const * (Z₀ : ℝ) := by
    have hswap_gz :
        (∑ z ∈ zHalfSet Z₀,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ g_z ∈ G_box,
              if g_z ∣ (z.1 * z.2).natAbs then ((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ)
              else 0)) =
        ∑ g_z ∈ G_box,
          (((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ)) *
            (∑ z ∈ (zHalfSet Z₀).filter (fun z => g_z ∣ (z.1 * z.2).natAbs),
              (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g_z _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    rw [hswap_gz]
    calc (∑ g_z ∈ G_box,
            (((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ)) *
              (∑ z ∈ (zHalfSet Z₀).filter (fun z => g_z ∣ (z.1 * z.2).natAbs),
                (1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))))
        ≤ ∑ g_z ∈ G_box,
            (((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ)) *
              (64 * (Z₀ : ℝ) * (g_z.divisors.card : ℝ) / (g_z : ℝ)) := by
          refine Finset.sum_le_sum fun g_z hgz => ?_
          exact mul_le_mul_of_nonneg_left
            (sum_zHalfSet_gcd_inv_sqrt_le hZ₀ (Finset.mem_Icc.mp hgz).1) (by positivity)
      _ = (64 * (Z₀ : ℝ)) *
            (∑ g_z ∈ G_box,
              ((g_z.divisors.card : ℝ) ^ 3) / ((g_z : ℝ) * Real.sqrt (g_z : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g_z _ => by ring
      _ ≤ (64 * (Z₀ : ℝ)) * (18 * divisorsPow16Const) :=
          mul_le_mul_of_nonneg_left (sum_divisors_cubed_div_mul_sqrt_le _) (by positivity)
      _ = 1152 * divisorsPow16Const * (Z₀ : ℝ) := by ring
  have hZ_card : ((zHalfSet Z₀).card : ℝ) ≤ 36 * (Z₀ : ℝ) ^ 2 := by
    have h1 : (zHalfSet Z₀).card ≤ (intBox2 (2 * Z₀)).card := Finset.card_filter_le _ _
    have h2 : (intBox2 (2 * Z₀)).card ≤ 9 * (2 * Z₀) ^ 2 := card_intBox2_le_nine_sq (by omega)
    have h3 : (zHalfSet Z₀).card ≤ 36 * Z₀ ^ 2 := by nlinarith
    exact_mod_cast h3
  have hP_sq_sum : (∑ P ∈ Finset.Icc 1 R, ((P.divisors.card : ℝ) ^ 2)) ≤
      16807 * (Real.log B) ^ 4 * (X₀ : ℝ) ^ 2 := by
    calc (∑ P ∈ Finset.Icc 1 R, ((P.divisors.card : ℝ) ^ 2))
        ≤ (R : ℝ) * ((Nat.log 2 R + 1 : ℕ) : ℝ) ^ 4 := sum_divisors_sq_Icc_le_local hR1
      _ ≤ (R : ℝ) * (7 * Real.log B) ^ 4 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (nat_log2_add_one_le_seven_log hB hR_le) 4)
            (Nat.cast_nonneg R)
      _ = 16807 * (Real.log B) ^ 4 * (X₀ : ℝ) ^ 2 := by dsimp [R]; push_cast; ring
  have hC1 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hL_pow4 : (Real.log B) ^ 4 ≤ (Real.log B) ^ 8 := by
    have h1 : (1 : ℝ) ≤ Real.log B := by linarith
    calc (Real.log B) ^ 4 = (Real.log B) ^ 4 * 1 := by ring
      _ ≤ (Real.log B) ^ 4 * (Real.log B) ^ 4 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (by positivity)
      _ = (Real.log B) ^ 8 := by ring
  have hterm1 :
      (∑ z ∈ zHalfSet Z₀,
        ∑ P ∈ Finset.Icc 1 R,
          ((11520 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            ((P.divisors.card : ℝ) *
              (wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P) *
                wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) P)))) ≤
      (11520 * 1152 * (2401 : ℝ) ^ 2) * divisorsPow16Const * (Real.log B) ^ 8 *
        ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
    calc (∑ z ∈ zHalfSet Z₀,
            ∑ P ∈ Finset.Icc 1 R,
              ((11520 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                ((P.divisors.card : ℝ) *
                  (wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P) *
                    wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) P))))
        = ∑ z ∈ zHalfSet Z₀,
            ((11520 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              (∑ P ∈ Finset.Icc 1 R,
                (P.divisors.card : ℝ) *
                  (wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P) *
                    wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) P))) :=
          Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ z ∈ zHalfSet Z₀,
            ((11520 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              ((2401 : ℝ) ^ 2 * (Real.log B) ^ 8 *
                (∑ g_z ∈ Finset.Icc 1 (4 * Z₀ ^ 2),
                  if g_z ∣ (z.1 * z.2).natAbs then
                    ((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ)
                  else 0)) :=
          Finset.sum_le_sum fun z hz =>
            mul_le_mul_of_nonneg_left (sum_P_wBad_wGood_le hB hX₀ hZ₀ hX_hi hz) (by positivity)
      _ = (11520 * (2401 : ℝ) ^ 2 * (Real.log B) ^ 8 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) *
            (∑ z ∈ zHalfSet Z₀,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ g_z ∈ G_box,
                  if g_z ∣ (z.1 * z.2).natAbs then
                    ((g_z.divisors.card : ℝ) ^ 2) / Real.sqrt (g_z : ℝ)
                  else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
      _ ≤ (11520 * (2401 : ℝ) ^ 2 * (Real.log B) ^ 8 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) *
            (1152 * divisorsPow16Const * (Z₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hZ_sum_gz (by positivity)
      _ = (11520 * 1152 * (2401 : ℝ) ^ 2) * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by ring
  have hterm2 :
      (∑ _z ∈ zHalfSet Z₀, ∑ P ∈ Finset.Icc 1 R, 60 * ((P.divisors.card : ℝ) ^ 2)) ≤
        (60 * 36 * 16807) * divisorsPow16Const * (Real.log B) ^ 8 *
          ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    calc ((zHalfSet Z₀).card : ℝ) * (60 * ∑ P ∈ Finset.Icc 1 R, ((P.divisors.card : ℝ) ^ 2))
        ≤ (36 * (Z₀ : ℝ) ^ 2) * (60 * (16807 * (Real.log B) ^ 4 * (X₀ : ℝ) ^ 2)) :=
          mul_le_mul hZ_card (mul_le_mul_of_nonneg_left hP_sq_sum (by norm_num))
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (by positivity)
      _ = (60 * 36 * 16807) * 1 * (Real.log B) ^ 4 * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by ring
      _ ≤ (60 * 36 * 16807) * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hC1 (by norm_num)) hL_pow4
              (by positivity) (by positivity))
            (by positivity)
  have htot :
      6 * ((11520 * 1152 * (2401 : ℝ) ^ 2) + (60 * 36 * 16807)) ≤ (10 : ℝ) ^ 15 := by norm_num
  have hsplit_sum :
      ∀ (S₁ : Finset (ℤ × ℤ)) (S₂ : Finset ℕ) (u v : (ℤ × ℤ) → ℕ → ℝ),
        (∑ z ∈ S₁, ∑ P ∈ S₂, (u z P + v z P)) =
          (∑ z ∈ S₁, ∑ P ∈ S₂, u z P) + (∑ z ∈ S₁, ∑ P ∈ S₂, v z P) := by
    intro S₁ S₂ u v
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_add_distrib
  calc (∑ xz ∈ dyadicXZShell X₀ Z₀,
          ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ))
      ≤ 6 * ∑ z ∈ zHalfSet Z₀, ∑ P ∈ Finset.Icc 1 R,
          (P.divisors.card : ℝ) * ((X_fib z P).card : ℝ) := hto_half
    _ ≤ 6 * (∑ z ∈ zHalfSet Z₀, ∑ P ∈ Finset.Icc 1 R,
          (((11520 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            ((P.divisors.card : ℝ) *
              (wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P) *
                wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) P))) +
          60 * ((P.divisors.card : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun P hP => hpt_zP z hz P hP)
          (by norm_num)
    _ = 6 * ((∑ z ∈ zHalfSet Z₀, ∑ P ∈ Finset.Icc 1 R,
            ((11520 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              ((P.divisors.card : ℝ) *
                (wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P) *
                  wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) P)))) +
          (∑ z ∈ zHalfSet Z₀, ∑ P ∈ Finset.Icc 1 R, 60 * ((P.divisors.card : ℝ) ^ 2))) := by
        rw [hsplit_sum (zHalfSet Z₀) (Finset.Icc 1 R)
          (fun z P => ((11520 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            ((P.divisors.card : ℝ) *
              (wBad (z.1 * z.2).natAbs (eBad (2 * (z.1 * z.2).natAbs) P) *
                wGood (z.1 * z.2) (eGood (2 * (z.1 * z.2).natAbs) P))))
          (fun _ P => 60 * ((P.divisors.card : ℝ) ^ 2))]
    _ ≤ 6 * (((11520 * 1152 * (2401 : ℝ) ^ 2) * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) +
          ((60 * 36 * 16807) * divisorsPow16Const * (Real.log B) ^ 8 *
            ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num)
    _ = (6 * ((11520 * 1152 * (2401 : ℝ) ^ 2) + (60 * 36 * 16807))) *
          (divisorsPow16Const * (Real.log B) ^ 8 * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) := by ring
    _ ≤ (10 : ℝ) ^ 15 * (divisorsPow16Const * (Real.log B) ^ 8 *
          ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right htot (by positivity)
    _ = (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
          ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by ring

private lemma sum_tau3_sQuad_dyadic_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X₀ Z₀ : ℕ} (hX₀ : 1 ≤ X₀) (hZ₀ : 1 ≤ Z₀)
    (hX_hi : X₀ ≤ Nat.floor B) (hZ_hi : Z₀ ≤ Nat.floor B) :
    (∑ xz ∈ dyadicXZShell X₀ Z₀,
      ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) ≤
    (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 * ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by
  rcases le_total X₀ Z₀ with hXZ | hZX
  · exact sum_tau3_sQuad_dyadic_le_of_x_le_z hB hX₀ hZ₀ hXZ hZ_hi
  · exact sum_tau3_sQuad_dyadic_le_of_z_lt_x hB hX₀ hZ₀ hZX hX_hi


private lemma sum_shavedXZPairs_tau_div_sq_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ e ∈ Finset.Icc 1 (Nat.floor B),
      ∑ xz ∈ shavedXZPairs B (e * k),
        (((e * k).divisors.card : ℝ) /
          ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2))) ≤
    49 * (10 : ℝ) ^ 15 * divisorsPow16Const * (k.divisors.card : ℝ) * (Real.log B) ^ 10 := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hB_ge1 : (1 : ℝ) ≤ B := (by norm_num : (1 : ℝ) ≤ 32 + 1).trans
    ((Real.add_one_le_exp 32).trans hB)
  let N := Nat.floor B
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hB_ge1
  let K_log := Nat.log 2 N + 1
  have hKlog_le : ((K_log : ℕ) : ℝ) ≤ 7 * Real.log B := by
    refine nat_log2_add_one_le_seven_log hB ?_
    calc (N : ℝ) ≤ B := Nat.floor_le hB_pos.le
      _ = 1 * B * 1 := by ring
      _ ≤ 7 * B * B :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hB_pos.le) hB_ge1
            zero_le_one (by positivity)
      _ = 7 * B ^ 2 := by ring
  let allXZ : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    ((intBox2 N) ×ˢ (intBox2 N)).filter fun xz =>
      IsCanon2 xz.1 ∧ IsCanon2 xz.2 ∧ ¬ IsSquare (xz.2.1 * xz.2.2)
  let E_set := Finset.Icc (1 : ℕ) N
  let w_xz (xz : (ℤ × ℤ) × (ℤ × ℤ)) : ℝ :=
    ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ) /
      ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2)
  have hto_allXZ :
      (∑ e ∈ E_set, ∑ xz ∈ shavedXZPairs B (e * k),
        (((e * k).divisors.card : ℝ) /
          ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2))) ≤
      (k.divisors.card : ℝ) * ∑ xz ∈ allXZ, w_xz xz := by
    have hsub_e : ∀ e ∈ E_set,
        (∑ xz ∈ shavedXZPairs B (e * k),
          (((e * k).divisors.card : ℝ) /
            ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2))) ≤
        ∑ xz ∈ allXZ,
          if ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 then
            (((e * k).divisors.card : ℝ) /
              ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2))
          else 0 := by
      intro e _
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro xz hxz
      obtain ⟨hbox, hx, hz, hnsq, _, _, hdvd⟩ := Finset.mem_filter.mp hxz
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hbox, hx, hz, hnsq⟩, hdvd⟩
    calc (∑ e ∈ E_set, ∑ xz ∈ shavedXZPairs B (e * k),
            (((e * k).divisors.card : ℝ) /
              ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2)))
        ≤ ∑ e ∈ E_set, ∑ xz ∈ allXZ,
            if ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 then
              (((e * k).divisors.card : ℝ) /
                ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2))
            else 0 := Finset.sum_le_sum hsub_e
      _ = ∑ xz ∈ allXZ, ∑ e ∈ E_set,
            if ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 then
              (((e * k).divisors.card : ℝ) /
                ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2))
            else 0 := Finset.sum_comm
      _ ≤ (k.divisors.card : ℝ) * ∑ xz ∈ allXZ, w_xz xz := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun xz hxz => ?_
          obtain ⟨_, hx, _, hnsq⟩ := Finset.mem_filter.mp hxz
          set S := (sQuad xz.2 xz.1).natAbs
          have hS1 : 1 ≤ S := Int.natAbs_pos.mpr (sQuad_ne_zero_of_not_isSquare hx.ne_zero hnsq)
          let E_f : Finset ℕ := E_set.filter (fun e : ℕ => ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1)
          have hEf_sub : E_f ⊆ S.divisors := by
            intro e he
            have hdvd_z : ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 := (Finset.mem_filter.mp he).2
            have hdvd_ek : e * k ∣ S := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdvd_z)
            exact Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right e k) hdvd_ek, by omega⟩
          have hsum_e :
              (∑ e ∈ E_f, ((e * k).divisors.card : ℝ)) ≤
                (k.divisors.card : ℝ) * ((∑ m ∈ S.divisors, m.divisors.card : ℕ) : ℝ) := by
            calc (∑ e ∈ E_f, ((e * k).divisors.card : ℝ))
                ≤ ∑ e ∈ E_f, (k.divisors.card : ℝ) * (e.divisors.card : ℝ) := by
                  refine Finset.sum_le_sum fun e _ => ?_
                  rw [mul_comm e k]
                  exact_mod_cast card_divisors_mul_le k e
              _ = (k.divisors.card : ℝ) * ∑ e ∈ E_f, (e.divisors.card : ℝ) := by
                  rw [← Finset.mul_sum]
              _ ≤ (k.divisors.card : ℝ) * ∑ m ∈ S.divisors, (m.divisors.card : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg hEf_sub fun _ _ _ => Nat.cast_nonneg _)
                    (Nat.cast_nonneg _)
              _ = (k.divisors.card : ℝ) * ((∑ m ∈ S.divisors, m.divisors.card : ℕ) : ℝ) := by
                  rw [Nat.cast_sum]
          have hrew :
              (∑ e ∈ E_set,
                if ((e * k : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 then
                  (((e * k).divisors.card : ℝ) /
                    ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2))
                else 0) =
              (∑ e ∈ E_f, ((e * k).divisors.card : ℝ)) /
                ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2) := by
            dsimp [E_f]
            rw [← Finset.sum_filter, Finset.sum_div]
          rw [hrew]
          dsimp [w_xz]
          have _ := hk
          calc (∑ e ∈ E_f, ((e * k).divisors.card : ℝ)) /
                  ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2)
              ≤ ((k.divisors.card : ℝ) * ((∑ m ∈ S.divisors, m.divisors.card : ℕ) : ℝ)) /
                  ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2) :=
                div_le_div_of_nonneg_right hsum_e (by positivity)
            _ = (k.divisors.card : ℝ) *
                  (((∑ m ∈ S.divisors, m.divisors.card : ℕ) : ℝ) /
                    ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2)) := by ring
  let IJ := (Finset.range K_log) ×ˢ (Finset.range K_log)
  have hall_cov : allXZ ⊆ IJ.biUnion (fun ij => dyadicXZShell (2 ^ ij.1) (2 ^ ij.2)) := by
    intro xz hxz
    obtain ⟨hbox, hx, hz, hnsq⟩ := Finset.mem_filter.mp hxz
    obtain ⟨hx_b, hz_b⟩ := Finset.mem_product.mp hbox
    have hx1 : 1 ≤ MaxNorm2 xz.1 := hx.maxNorm2_pos
    have hz1 : 1 ≤ MaxNorm2 xz.2 := hz.maxNorm2_pos
    have hxN : MaxNorm2 xz.1 ≤ N := mem_intBox2_iff.mp hx_b
    have hzN : MaxNorm2 xz.2 ≤ N := mem_intBox2_iff.mp hz_b
    let i := Nat.log 2 (MaxNorm2 xz.1)
    let j := Nat.log 2 (MaxNorm2 xz.2)
    have hi_lt : i < K_log := Nat.lt_succ_of_le (Nat.log_mono_right hxN)
    have hj_lt : j < K_log := Nat.lt_succ_of_le (Nat.log_mono_right hzN)
    have hx_lo : 2 ^ i ≤ MaxNorm2 xz.1 := Nat.pow_log_le_self 2 (by omega)
    have hz_lo : 2 ^ j ≤ MaxNorm2 xz.2 := Nat.pow_log_le_self 2 (by omega)
    have hx_hi : MaxNorm2 xz.1 < 2 * 2 ^ i := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (MaxNorm2 xz.1)
      rwa [pow_succ, mul_comm] at this
    have hz_hi : MaxNorm2 xz.2 < 2 * 2 ^ j := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (MaxNorm2 xz.2)
      rwa [pow_succ, mul_comm] at this
    exact Finset.mem_biUnion.mpr ⟨(i, j),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_lt, Finset.mem_range.mpr hj_lt⟩,
      Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hx_hi.le, hx, hx_lo, hx_hi⟩,
         Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hz_hi.le, hz, hnsq, hz_lo, hz_hi⟩⟩⟩
  have hshell_le : ∀ ij ∈ IJ,
      (∑ xz ∈ dyadicXZShell (2 ^ ij.1) (2 ^ ij.2), w_xz xz) ≤
        (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hi_r, hj_r⟩ := Finset.mem_product.mp hij
    have hi_le : i ≤ Nat.log 2 N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_r)
    have hj_le : j ≤ Nat.log 2 N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_r)
    have h2i_pos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
    have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    have h2i_N : 2 ^ i ≤ N := (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mp hi_le
    have h2j_N : 2 ^ j ≤ N := (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mp hj_le
    have hXi_r : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast h2i_pos
    have hZj_r : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast h2j_pos
    have hpt_sh : ∀ xz ∈ dyadicXZShell (2 ^ i) (2 ^ j),
        w_xz xz ≤
          ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ) /
            (((2 ^ i : ℕ) : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) ^ 2) := by
      intro xz hxz
      obtain ⟨hx_m, hz_m⟩ := Finset.mem_product.mp hxz
      have hx_lo : ((2 ^ i : ℕ) : ℝ) ≤ (MaxNorm2 xz.1 : ℝ) :=
        by exact_mod_cast (Finset.mem_filter.mp hx_m).2.2.1
      have hz_lo : ((2 ^ j : ℕ) : ℝ) ≤ (MaxNorm2 xz.2 : ℝ) :=
        by exact_mod_cast (Finset.mem_filter.mp hz_m).2.2.2.1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (mul_le_mul (pow_le_pow_left₀ hXi_r.le hx_lo 2)
          (pow_le_pow_left₀ hZj_r.le hz_lo 2) (by positivity) (by positivity))
    calc (∑ xz ∈ dyadicXZShell (2 ^ i) (2 ^ j), w_xz xz)
        ≤ ∑ xz ∈ dyadicXZShell (2 ^ i) (2 ^ j),
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ) /
              (((2 ^ i : ℕ) : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum hpt_sh
      _ = (∑ xz ∈ dyadicXZShell (2 ^ i) (2 ^ j),
            ((∑ m ∈ (sQuad xz.2 xz.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) /
            (((2 ^ i : ℕ) : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.sum_div]
      _ ≤ ((10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 *
            (((2 ^ i : ℕ) : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) ^ 2)) /
            (((2 ^ i : ℕ) : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right
            (sum_tau3_sQuad_dyadic_le hB h2i_pos h2j_pos h2i_N h2j_N) (by positivity)
      _ = (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8 := by
          have hne : (((2 ^ i : ℕ) : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
          field_simp [hne]
  have hIJ_card : (IJ.card : ℝ) ≤ 49 * (Real.log B) ^ 2 := by
    have hc : (IJ.card : ℝ) = ((K_log : ℕ) : ℝ) ^ 2 := by
      dsimp [IJ]; simp [sq]
    rw [hc]
    calc ((K_log : ℕ) : ℝ) ^ 2 ≤ (7 * Real.log B) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hKlog_le 2
      _ = 49 * (Real.log B) ^ 2 := by ring
  have hall_sum :
      (∑ xz ∈ allXZ, w_xz xz) ≤
        49 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 10 := by
    have hC1 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
    have hL_nn : 0 ≤ Real.log B := Real.log_nonneg hB_ge1
    calc (∑ xz ∈ allXZ, w_xz xz)
        ≤ ∑ xz ∈ IJ.biUnion (fun ij => dyadicXZShell (2 ^ ij.1) (2 ^ ij.2)), w_xz xz :=
          Finset.sum_le_sum_of_subset_of_nonneg hall_cov fun _ _ _ =>
            div_nonneg (Nat.cast_nonneg _) (by positivity)
      _ ≤ ∑ ij ∈ IJ, ∑ xz ∈ dyadicXZShell (2 ^ ij.1) (2 ^ ij.2), w_xz xz :=
          sum_biUnion_nonneg_le _ _ _ fun _ =>
            div_nonneg (Nat.cast_nonneg _) (by positivity)
      _ ≤ ∑ _ij ∈ IJ, ((10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8) :=
          Finset.sum_le_sum hshell_le
      _ = (IJ.card : ℝ) * ((10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (49 * (Real.log B) ^ 2) * ((10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 8) :=
          mul_le_mul_of_nonneg_right hIJ_card (by positivity)
      _ = 49 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 10 := by ring
  calc (∑ e ∈ E_set, ∑ xz ∈ shavedXZPairs B (e * k),
          (((e * k).divisors.card : ℝ) /
            ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2)))
      ≤ (k.divisors.card : ℝ) *
          (49 * (10 : ℝ) ^ 15 * divisorsPow16Const * (Real.log B) ^ 10) :=
        hto_allXZ.trans (mul_le_mul_of_nonneg_left hall_sum (Nat.cast_nonneg _))
    _ = 49 * (10 : ℝ) ^ 15 * divisorsPow16Const * (k.divisors.card : ℝ) * (Real.log B) ^ 10 := by
        ring

/-! ### Subsection 3.3a: `2D` Shear Volume, Fubini Step Sandwiching & Geometric Packing -/

private def shearLin (p₁ p₂ q₁ q₂ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (p₁, p₂) + (LinearMap.snd ℝ ℝ ℝ).smulRight (q₁, q₂)

private lemma shearLin_apply (p₁ p₂ q₁ q₂ τ w : ℝ) :
    shearLin p₁ p₂ q₁ q₂ (τ, w) = (p₁ * τ + q₁ * w, p₂ * τ + q₂ * w) := by
  dsimp [shearLin]; ext <;> dsimp <;> ring

private lemma det_shearLin (p₁ p₂ q₁ q₂ : ℝ) :
    LinearMap.det (shearLin p₁ p₂ q₁ q₂) = p₁ * q₂ - p₂ * q₁ := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun f => by ext i; fin_cases i <;> simp
      right_inv := fun p => by cases p; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := (Pi.basisFun ℝ (Fin 2)).map e
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, e, shearLin, LinearMap.toMatrix_apply, Pi.basisFun_apply]
  ring

private lemma volume_image_shearLin (p₁ p₂ q₁ q₂ : ℝ) (s : Set (ℝ × ℝ)) :
    volume (shearLin p₁ p₂ q₁ q₂ '' s) = ENNReal.ofReal |p₁ * q₂ - p₂ * q₁| * volume s := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.addHaar_image_linearMap volume (shearLin p₁ p₂ q₁ q₂) s, det_shearLin]

private lemma volume_preimage_shearLin {p₁ p₂ q₁ q₂ : ℝ}
    (hdet : p₁ * q₂ - p₂ * q₁ ≠ 0) (s : Set (ℝ × ℝ)) :
    volume ((shearLin p₁ p₂ q₁ q₂) ⁻¹' s) =
      ENNReal.ofReal (1 / |p₁ * q₂ - p₂ * q₁|) * volume s := by
  set D := p₁ * q₂ - p₂ * q₁
  let invL := shearLin (q₂ / D) (-p₂ / D) (-q₁ / D) (p₁ / D)
  have hpre : (shearLin p₁ p₂ q₁ q₂) ⁻¹' s = invL '' s := by
    ext ⟨τ, w⟩
    constructor
    · intro h
      refine ⟨shearLin p₁ p₂ q₁ q₂ (τ, w), h, ?_⟩
      dsimp [invL]
      rw [shearLin_apply, shearLin_apply]
      ext <;> dsimp <;> field_simp [hdet] <;> ring
    · rintro ⟨⟨u, v⟩, huv, heq⟩
      rw [← heq, Set.mem_preimage]
      dsimp [invL]
      rw [shearLin_apply, shearLin_apply]
      have h1 : p₁ * (q₂ / D * u + -q₁ / D * v) + q₁ * (-p₂ / D * u + p₁ / D * v) = u := by
        field_simp [hdet]; dsimp [D]; ring
      have h2 : p₂ * (q₂ / D * u + -q₁ / D * v) + q₂ * (-p₂ / D * u + p₁ / D * v) = v := by
        field_simp [hdet]; dsimp [D]; ring
      rwa [h1, h2]
  have hinv_det : |(q₂ / D) * (p₁ / D) - (-p₂ / D) * (-q₁ / D)| = 1 / |D| := by
    have heq : (q₂ / D) * (p₁ / D) - (-p₂ / D) * (-q₁ / D) = 1 / D := by
      have : q₂ * p₁ - p₂ * q₁ = D := by dsimp [D]; ring
      field_simp [hdet]; linarith
    rw [heq, one_div, abs_inv, one_div]
  rw [hpre, volume_image_shearLin, hinv_det]

private lemma volume_real_preimage_shearLin {p₁ p₂ q₁ q₂ : ℝ}
    (hdet : 0 < p₁ * q₂ - p₂ * q₁) (s : Set (ℝ × ℝ)) :
    MeasureTheory.volume.real ((shearLin p₁ p₂ q₁ q₂) ⁻¹' s) =
      (1 / (p₁ * q₂ - p₂ * q₁)) * MeasureTheory.volume.real s := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      volume_preimage_shearLin hdet.ne', abs_of_pos hdet,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

private lemma volume_smul_R2 (r : ℝ) (s : Set (ℝ × ℝ)) :
    volume (r • s) = ENNReal.ofReal (r ^ 2) * volume s := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.addHaar_smul volume r s]
  have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [hfr, abs_of_nonneg (sq_nonneg r)]

private lemma volume_real_smul_R2 (r : ℝ) (s : Set (ℝ × ℝ)) :
    MeasureTheory.volume.real (r • s) = r ^ 2 * MeasureTheory.volume.real s := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, volume_smul_R2,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]

private lemma volume_Ioc_unit (u : ℤ) :
    volume (Set.Ioc ((u : ℝ) - 1 / 2) ((u : ℝ) + 1 / 2)) = 1 := by
  rw [Real.volume_Ioc]
  have : ((u : ℝ) + 1 / 2) - ((u : ℝ) - 1 / 2) = 1 := by ring
  rw [this, ENNReal.ofReal_one]

private lemma volume_preimage_add_right_R (T : Set ℝ) (c : ℝ) :
    volume { τ : ℝ | τ + c ∈ T } = volume T := by
  change volume ((fun τ : ℝ => τ + c) ⁻¹' T) = volume T
  exact measure_preimage_add_right volume c T

private lemma sum_slice_le_volume_real_of_step {U : ℕ}
    {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    (c : ℤ → ENNReal)
    (hpt : ∀ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ),
      ∀ w ∈ Set.Ioc ((u : ℝ) - 1 / 2) ((u : ℝ) + 1 / 2),
        c u ≤ volume { τ : ℝ | (τ, w) ∈ S }) :
    (∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), (c u).toReal) ≤ MeasureTheory.volume.real S := by
  let Piece (u : ℤ) : Set (ℝ × ℝ) :=
    S ∩ (Set.univ ×ˢ Set.Ioc ((u : ℝ) - 1 / 2) ((u : ℝ) + 1 / 2))
  have hPiece_disj : ∀ u₁ ∈ Finset.Icc (-(U : ℤ)) (U : ℤ),
      ∀ u₂ ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), u₁ ≠ u₂ → Disjoint (Piece u₁) (Piece u₂) := by
    intro u₁ _ u₂ _ hne
    rw [Set.disjoint_left]
    rintro ⟨_, w⟩ ⟨_, _, hw1a, hw1b⟩ ⟨_, _, hw2a, hw2b⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (u₁ : ℝ) + 1 ≤ (u₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith
    · have : (u₂ : ℝ) + 1 ≤ (u₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith
  have hPiece_meas : ∀ u : ℤ, MeasurableSet (Piece u) := fun u =>
    hS_meas.inter (MeasurableSet.univ.prod measurableSet_Ioc)
  have hsum_le : (∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), c u) ≤ volume S := by
    calc (∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), c u)
        ≤ ∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), volume (Piece u) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Measure.volume_eq_prod, Measure.prod_apply_symm (hPiece_meas u)]
          calc c u = c u * volume (Set.Ioc ((u : ℝ) - 1 / 2) ((u : ℝ) + 1 / 2)) := by
                rw [volume_Ioc_unit, mul_one]
            _ = ∫⁻ w, (Set.Ioc ((u : ℝ) - 1 / 2) ((u : ℝ) + 1 / 2)).indicator
                  (fun _ => c u) w := by
                rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
            _ ≤ ∫⁻ w, volume ((fun τ : ℝ => (τ, w)) ⁻¹' Piece u) := by
                refine lintegral_mono fun w => ?_
                by_cases hw : w ∈ Set.Ioc ((u : ℝ) - 1 / 2) ((u : ℝ) + 1 / 2)
                · rw [Set.indicator_of_mem hw]
                  have heq : (fun τ : ℝ => (τ, w)) ⁻¹' Piece u = { τ : ℝ | (τ, w) ∈ S } := by
                    ext τ; exact ⟨fun h => h.1, fun h => ⟨h, trivial, hw⟩⟩
                  rw [heq]; exact hpt u hu w hw
                · rw [Set.indicator_of_notMem hw]; exact zero_le
      _ = volume (⋃ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), Piece u) :=
          (measure_biUnion_finset hPiece_disj (fun u _ => hPiece_meas u)).symm
      _ ≤ volume S := measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  have hc_fin : ∀ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), c u ≠ ⊤ := fun u hu =>
    ne_top_of_le_ne_top hS_fin
      ((Finset.single_le_sum (fun _ _ => zero_le) hu).trans hsum_le)
  rw [MeasureTheory.measureReal_def, ← ENNReal.toReal_sum hc_fin]
  exact ENNReal.toReal_mono hS_fin hsum_le

private lemma volume_real_le_sum_slice_of_step {U : ℕ}
    {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S)
    (hS_w : ∀ p ∈ S, p.2 ∈ Set.Ioc (-(U : ℝ) - 1 / 2) ((U : ℝ) + 1 / 2))
    (c : ℤ → ENNReal) (hc_fin : ∀ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), c u ≠ ⊤)
    (hpt : ∀ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ),
      ∀ w ∈ Set.Ioc ((u : ℝ) - 1 / 2) ((u : ℝ) + 1 / 2),
        volume { τ : ℝ | (τ, w) ∈ S } ≤ c u) :
    MeasureTheory.volume.real S ≤ ∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), (c u).toReal := by
  let Piece (u : ℤ) : Set (ℝ × ℝ) :=
    S ∩ (Set.univ ×ˢ Set.Ioc ((u : ℝ) - 1 / 2) ((u : ℝ) + 1 / 2))
  have hS_union : S ⊆ ⋃ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), Piece u := by
    rintro ⟨τ, w⟩ h
    have hw := hS_w (τ, w) h
    let u : ℤ := Int.ceil (w - 1 / 2)
    have hu1 : (u : ℝ) - 1 / 2 < w := by
      have : (u : ℝ) < (w - 1 / 2) + 1 := Int.ceil_lt_add_one (w - 1 / 2)
      linarith
    have hu2 : w ≤ (u : ℝ) + 1 / 2 := by
      have : w - 1 / 2 ≤ (u : ℝ) := Int.le_ceil (w - 1 / 2)
      linarith
    have hu_lo : -(U : ℤ) ≤ u := by
      have : (-(U : ℤ) - 1 : ℝ) < (u : ℝ) := by push_cast; linarith [hw.1]
      have hz : (-(U : ℤ) - 1 : ℤ) < u := by exact_mod_cast this
      omega
    have hu_hi : u ≤ (U : ℤ) := by
      have : (u : ℝ) < ((U : ℤ) + 1 : ℝ) := by push_cast; linarith [hw.2]
      have hz : u < (U : ℤ) + 1 := by exact_mod_cast this
      omega
    exact Set.mem_iUnion₂.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu_lo, hu_hi⟩, h, trivial, hu1, hu2⟩
  have hPiece_meas : ∀ u : ℤ, MeasurableSet (Piece u) := fun u =>
    hS_meas.inter (MeasurableSet.univ.prod measurableSet_Ioc)
  have hsum_ge : volume S ≤ ∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), c u := by
    calc volume S
        ≤ volume (⋃ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), Piece u) := measure_mono hS_union
      _ ≤ ∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), volume (Piece u) := measure_biUnion_finset_le _ _
      _ ≤ ∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), c u := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Measure.volume_eq_prod, Measure.prod_apply_symm (hPiece_meas u)]
          calc ∫⁻ w, volume ((fun τ : ℝ => (τ, w)) ⁻¹' Piece u)
              ≤ ∫⁻ w, (Set.Ioc ((u : ℝ) - 1 / 2) ((u : ℝ) + 1 / 2)).indicator
                  (fun _ => c u) w := by
                refine lintegral_mono fun w => ?_
                by_cases hw : w ∈ Set.Ioc ((u : ℝ) - 1 / 2) ((u : ℝ) + 1 / 2)
                · rw [Set.indicator_of_mem hw]
                  have heq : (fun τ : ℝ => (τ, w)) ⁻¹' Piece u = { τ : ℝ | (τ, w) ∈ S } := by
                    ext τ; exact ⟨fun h => h.1, fun h => ⟨h, trivial, hw⟩⟩
                  rw [heq]; exact hpt u hu w hw
                · rw [Set.indicator_of_notMem hw]
                  have hemp : (fun τ : ℝ => (τ, w)) ⁻¹' Piece u = ∅ := by
                    ext τ; exact ⟨fun h => False.elim (hw h.2.2), False.elim⟩
                  rw [hemp, measure_empty]
            _ = c u * volume (Set.Ioc ((u : ℝ) - 1 / 2) ((u : ℝ) + 1 / 2)) := by
                rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
            _ = c u := by rw [volume_Ioc_unit, mul_one]
  have hsum_fin : (∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), c u) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun u hu => (hc_fin u hu).lt_top).ne
  rw [MeasureTheory.measureReal_def, ← ENNReal.toReal_sum hc_fin]
  exact ENNReal.toReal_mono hsum_fin hsum_ge

private lemma measurableSet_paramYSet (R_y R_f H : ℝ) (e : ℕ) (x z : ℤ × ℤ) :
    MeasurableSet (paramYSet R_y R_f H e x z) := by
  unfold paramYSet
  have c_norm : Continuous realNorm2 := by unfold realNorm2; fun_prop
  have c_f1 : Continuous (fun η : ℝ × ℝ => |F1Real x η|) := by unfold F1Real; fun_prop
  have c_f2 : Continuous (fun η : ℝ × ℝ => |F2Real x z η|) := by unfold F2Real; fun_prop
  have c_h : Continuous (fun η : ℝ × ℝ =>
      (MaxNorm2 x : ℝ) * realNorm2 η * (MaxNorm2 z : ℝ) *
        max (|F1Real x η| * (MaxNorm2 z : ℝ)) |F2Real x z η|) := by
    exact (((continuous_const.mul c_norm).mul continuous_const).mul
      ((c_f1.mul continuous_const).max c_f2))
  exact (isOpen_lt continuous_const c_norm).measurableSet.inter
    ((isOpen_lt continuous_const c_f1).measurableSet.inter
      (isClosed_le c_h continuous_const).measurableSet)

private lemma volume_paramYSet_ne_top {R_y R_f : ℝ} (hRy : 0 ≤ R_y) (hRf : 0 < R_f)
    (H : ℝ) (e : ℕ) {x z : ℤ × ℤ} (hx : 1 ≤ MaxNorm2 x) (hz : 1 ≤ MaxNorm2 z) :
    volume (paramYSet R_y R_f H e x z) ≠ ⊤ := by
  rcases le_or_gt H 0 with hH | hH
  · have hemp : paramYSet R_y R_f H e x z = ∅ := by
      ext η
      simp only [paramYSet, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3⟩
      have hX : (1 : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast hx
      have hZ : (1 : ℝ) ≤ (MaxNorm2 z : ℝ) := by exact_mod_cast hz
      have hnorm_pos : 0 < realNorm2 η := lt_of_le_of_lt hRy h1
      have hf1_pos : 0 < |F1Real x η| := lt_of_lt_of_le hRf h2.le
      have hmax_pos : 0 < max (|F1Real x η| * (MaxNorm2 z : ℝ)) |F2Real x z η| :=
        lt_of_lt_of_le (by positivity) (le_max_left _ _)
      have hlhs_pos :
          0 < (MaxNorm2 x : ℝ) * realNorm2 η * (MaxNorm2 z : ℝ) *
            max (|F1Real x η| * (MaxNorm2 z : ℝ)) |F2Real x z η| := by positivity
      have hrhs_np : (e : ℝ) * H ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg e) hH
      linarith
    rw [hemp, measure_empty]; exact ENNReal.zero_ne_top
  · let M : ℝ := ((e : ℝ) * H) / R_f
    have hsub : paramYSet R_y R_f H e x z ⊆ Set.Icc (-M) M ×ˢ Set.Icc (-M) M := by
      intro η ⟨_, h2, h3⟩
      have hX : (1 : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast hx
      have hZ : (1 : ℝ) ≤ (MaxNorm2 z : ℝ) := by exact_mod_cast hz
      have hnorm_nn : 0 ≤ realNorm2 η := le_trans (abs_nonneg η.1) (le_max_left _ _)
      have hprod_ge : realNorm2 η * R_f ≤
          (MaxNorm2 x : ℝ) * realNorm2 η * (MaxNorm2 z : ℝ) *
            max (|F1Real x η| * (MaxNorm2 z : ℝ)) |F2Real x z η| := by
        calc realNorm2 η * R_f
            = 1 * realNorm2 η * 1 * (R_f * 1) := by ring
          _ ≤ (MaxNorm2 x : ℝ) * realNorm2 η * (MaxNorm2 z : ℝ) *
                (|F1Real x η| * (MaxNorm2 z : ℝ)) :=
              mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_right hX hnorm_nn) hZ zero_le_one (by positivity))
                (mul_le_mul h2.le hZ zero_le_one (le_trans hRf.le h2.le))
                (by positivity) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      have hnorm_le : realNorm2 η ≤ M := by
        dsimp [M]; rw [le_div_iff₀ hRf]; exact hprod_ge.trans h3
      exact ⟨abs_le.mp ((le_max_left _ _).trans hnorm_le),
        abs_le.mp ((le_max_right _ _).trans hnorm_le)⟩
    have hbox_fin : volume (Set.Icc (-M) M ×ˢ Set.Icc (-M) M) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hbox_fin (measure_mono hsub)

private lemma realNorm2_smul {r : ℝ} (hr : 0 ≤ r) (η : ℝ × ℝ) :
    realNorm2 (r • η) = r * realNorm2 η := by
  unfold realNorm2
  change max |r * η.1| |r * η.2| = r * max |η.1| |η.2|
  rw [abs_mul, abs_mul, abs_of_nonneg hr, mul_max_of_nonneg _ _ hr]

private lemma abs_F1Real_smul {r : ℝ} (hr : 0 ≤ r) (x : ℤ × ℤ) (η : ℝ × ℝ) :
    |F1Real x (r • η)| = r * |F1Real x η| := by
  have : F1Real x (r • η) = r * F1Real x η := by
    unfold F1Real; change (x.1 : ℝ) * (r * η.2) - (x.2 : ℝ) * (r * η.1) = _; ring
  rw [this, abs_mul, abs_of_nonneg hr]

private lemma abs_F2Real_smul {r : ℝ} (hr : 0 ≤ r) (x z : ℤ × ℤ) (η : ℝ × ℝ) :
    |F2Real x z (r • η)| = r * |F2Real x z η| := by
  have : F2Real x z (r • η) = r * F2Real x z η := by
    unfold F2Real
    change (x.1 : ℝ) * (r * η.1) * (z.2 : ℝ) - (x.2 : ℝ) * (r * η.2) * (z.1 : ℝ) = _
    ring
  rw [this, abs_mul, abs_of_nonneg hr]

private lemma smul_paramYSet {r : ℝ} (hr : 0 < r) (R_y R_f H : ℝ) (e : ℕ) (x z : ℤ × ℤ) :
    r • paramYSet R_y R_f H e x z =
      paramYSet (r * R_y) (r * R_f) (r ^ 2 * H) e x z := by
  ext η
  constructor
  · rintro ⟨ω, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [realNorm2_smul hr.le]; exact mul_lt_mul_of_pos_left h1 hr
    · rw [abs_F1Real_smul hr.le]; exact mul_lt_mul_of_pos_left h2 hr
    · rw [realNorm2_smul hr.le, abs_F1Real_smul hr.le, abs_F2Real_smul hr.le]
      have hmax : max (r * |F1Real x ω| * (MaxNorm2 z : ℝ)) (r * |F2Real x z ω|) =
          r * max (|F1Real x ω| * (MaxNorm2 z : ℝ)) |F2Real x z ω| := by
        rw [mul_assoc r, ← mul_max_of_nonneg _ _ hr.le]
      rw [hmax]
      calc (MaxNorm2 x : ℝ) * (r * realNorm2 ω) * (MaxNorm2 z : ℝ) *
              (r * max (|F1Real x ω| * (MaxNorm2 z : ℝ)) |F2Real x z ω|)
          = r ^ 2 * ((MaxNorm2 x : ℝ) * realNorm2 ω * (MaxNorm2 z : ℝ) *
              max (|F1Real x ω| * (MaxNorm2 z : ℝ)) |F2Real x z ω|) := by ring
        _ ≤ r ^ 2 * ((e : ℝ) * H) := mul_le_mul_of_nonneg_left h3 (sq_nonneg r)
        _ = (e : ℝ) * (r ^ 2 * H) := by ring
  · intro ⟨h1, h2, h3⟩
    have hri : 0 < r⁻¹ := inv_pos.mpr hr
    refine ⟨r⁻¹ • η, ⟨?_, ?_, ?_⟩, smul_inv_smul₀ hr.ne' η⟩
    · rw [realNorm2_smul hri.le]; exact (lt_inv_mul_iff₀ hr).mpr h1
    · rw [abs_F1Real_smul hri.le]; exact (lt_inv_mul_iff₀ hr).mpr h2
    · rw [realNorm2_smul hri.le, abs_F1Real_smul hri.le, abs_F2Real_smul hri.le]
      have hmax : max (r⁻¹ * |F1Real x η| * (MaxNorm2 z : ℝ)) (r⁻¹ * |F2Real x z η|) =
          r⁻¹ * max (|F1Real x η| * (MaxNorm2 z : ℝ)) |F2Real x z η| := by
        rw [mul_assoc r⁻¹, ← mul_max_of_nonneg _ _ hri.le]
      rw [hmax]
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
      rw [← mul_le_mul_iff_right₀ hr2_pos]
      have hcancel : r ^ 2 * ((MaxNorm2 x : ℝ) * (r⁻¹ * realNorm2 η) * (MaxNorm2 z : ℝ) *
          (r⁻¹ * max (|F1Real x η| * (MaxNorm2 z : ℝ)) |F2Real x z η|)) =
          (MaxNorm2 x : ℝ) * realNorm2 η * (MaxNorm2 z : ℝ) *
            max (|F1Real x η| * (MaxNorm2 z : ℝ)) |F2Real x z η| := by
        field_simp [hr.ne']
      rw [hcancel]; linarith

private lemma volume_real_paramYSet_homog {r : ℝ} (hr : 0 < r)
    (R_y R_f H : ℝ) (e : ℕ) (x z : ℤ × ℤ) :
    MeasureTheory.volume.real (paramYSet (r * R_y) (r * R_f) (r ^ 2 * H) e x z) =
      r ^ 2 * MeasureTheory.volume.real (paramYSet R_y R_f H e x z) := by
  rw [← smul_paramYSet hr, volume_real_smul_R2]

private lemma volume_real_paramYSet_le {B R_y R_f H : ℝ} (hB : Real.exp 32 ≤ B)
    {e : ℕ} (he : 1 ≤ e) {x z : ℤ × ℤ} (hx : 1 ≤ MaxNorm2 x) (hz : 1 ≤ MaxNorm2 z)
    (hRy : (MaxNorm2 x : ℝ) ≤ R_y) (hRf : (e : ℝ) ≤ R_f)
    (hH_pos : 0 < H) (hH_hi : H ≤ 16 * B) :
    MeasureTheory.volume.real (paramYSet R_y R_f H e x z) ≤
      (64 * (e : ℝ) * H * Real.log B) / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hB_ge33 : (33 : ℝ) ≤ B := (by norm_num : (33 : ℝ) ≤ 32 + 1).trans
    ((Real.add_one_le_exp 32).trans hB)
  let X := MaxNorm2 x
  let Z := MaxNorm2 z
  have hX_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hx
  have hZ_r : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hz
  have he_r : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  let M_H := Nat.ceil H + 1
  let K_j := Nat.log 2 M_H + 1
  have hKj_le : ((K_j : ℕ) : ℝ) ≤ 7 * Real.log B := by
    refine nat_log2_add_one_le_seven_log hB ?_
    have hceil : ((Nat.ceil H : ℕ) : ℝ) < H + 1 := Nat.ceil_lt_add_one hH_pos.le
    have hMH : (M_H : ℝ) ≤ 16 * B + 2 := by dsimp [M_H]; push_cast; linarith
    have h2 : 16 * B + 2 ≤ 7 * B ^ 2 := by nlinarith
    exact hMH.trans h2
  let Ω := paramYSet R_y R_f H e x z
  let S_sh (j : ℕ) : Set (ℝ × ℝ) :=
    { η ∈ Ω | (e : ℝ) * (2 : ℝ) ^ j ≤ |F1Real x η| ∧
      |F1Real x η| ≤ (e : ℝ) * (2 : ℝ) ^ (j + 1) }
  have hcov : Ω ⊆ ⋃ j ∈ Finset.range K_j, S_sh j := by
    intro η hη
    have h1 := hη.1
    have h2 := hη.2.1
    have h3 := hη.2.2
    have hf1_gt : (e : ℝ) < |F1Real x η| := lt_of_le_of_lt hRf h2
    have hnorm_gt : (1 : ℝ) < realNorm2 η := lt_of_le_of_lt (hX_r.trans hRy) h1
    have hf1_hi : |F1Real x η| ≤ (e : ℝ) * H := by
      have hprod : 1 * 1 * 1 * (|F1Real x η| * 1) ≤
          (X : ℝ) * realNorm2 η * (Z : ℝ) * (|F1Real x η| * (Z : ℝ)) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul hX_r hnorm_gt.le zero_le_one (by positivity))
            hZ_r zero_le_one (by positivity))
          (mul_le_mul le_rfl hZ_r zero_le_one (by positivity))
          (by positivity) (by positivity)
      linarith [hprod.trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans h3)]
    let q := Nat.floor (|F1Real x η| / (e : ℝ))
    have hrat_ge1 : (1 : ℝ) ≤ |F1Real x η| / (e : ℝ) := (one_le_div (by positivity)).mpr hf1_gt.le
    have hrat_hi : |F1Real x η| / (e : ℝ) ≤ (M_H : ℝ) := by
      have h1' : |F1Real x η| / (e : ℝ) ≤ H := (div_le_iff₀' (by positivity)).mpr hf1_hi
      have h2' : H ≤ (M_H : ℝ) := (Nat.le_ceil H).trans (by dsimp [M_H]; push_cast; linarith)
      exact h1'.trans h2'
    have hq1 : 1 ≤ q := Nat.floor_pos.mpr hrat_ge1
    have hqM : q ≤ M_H := Nat.floor_le_of_le hrat_hi
    let j := Nat.log 2 q
    have hj_lt : j < K_j := Nat.lt_succ_of_le (Nat.log_mono_right hqM)
    have hlo_j : (e : ℝ) * (2 : ℝ) ^ j ≤ |F1Real x η| := by
      rw [← le_div_iff₀' (by positivity)]
      have h2q : ((2 ^ j : ℕ) : ℝ) ≤ (q : ℝ) :=
        by exact_mod_cast (Nat.pow_log_le_self 2 (by omega : q ≠ 0))
      push_cast at h2q
      exact h2q.trans (Nat.floor_le (by positivity))
    have hhi_j : |F1Real x η| ≤ (e : ℝ) * (2 : ℝ) ^ (j + 1) := by
      rw [← div_le_iff₀' (by positivity)]
      have hlt1 : |F1Real x η| / (e : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have hq2 : q + 1 ≤ 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
      have hq2_r : (q : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hq2
      exact hlt1.le.trans hq2_r
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hη, hlo_j, hhi_j⟩
  have hsh_vol : ∀ j ∈ Finset.range K_j,
      volume (S_sh j) ≤
        ENNReal.ofReal ((8 * (e : ℝ) * H) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) := by
    intro j _
    let W_j : ℝ := (e : ℝ) * (2 : ℝ) ^ (j + 1)
    let R_j : ℝ := H / (((2 : ℝ) ^ j) * (X : ℝ) * (Z : ℝ) ^ 2)
    have hWj_nn : 0 ≤ W_j := by dsimp [W_j]; positivity
    have hRj_nn : 0 ≤ R_j := by dsimp [R_j]; positivity
    have hnorm_Rj : ∀ η ∈ S_sh j, realNorm2 η ≤ R_j := by
      rintro η ⟨⟨_, _, h3⟩, hlo, _⟩
      have hnorm_nn : 0 ≤ realNorm2 η := le_trans (abs_nonneg η.1) (le_max_left _ _)
      dsimp [R_j]
      rw [le_div_iff₀ (by positivity)]
      calc realNorm2 η * ((2 : ℝ) ^ j * (X : ℝ) * (Z : ℝ) ^ 2)
          = (1 / (e : ℝ)) * ((X : ℝ) * realNorm2 η * (Z : ℝ) *
              (((e : ℝ) * (2 : ℝ) ^ j) * (Z : ℝ))) := by
            field_simp [(by positivity : (e : ℝ) ≠ 0)]
        _ ≤ (1 / (e : ℝ)) * ((X : ℝ) * realNorm2 η * (Z : ℝ) *
              max (|F1Real x η| * (Z : ℝ)) |F2Real x z η|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_right hlo (by positivity)).trans (le_max_left _ _))
                (by positivity))
              (by positivity)
        _ ≤ (1 / (e : ℝ)) * ((e : ℝ) * H) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = H := by field_simp [(by positivity : (e : ℝ) ≠ 0)]
    let Box_j : Set (ℝ × ℝ) := Set.Icc (-W_j) W_j ×ˢ Set.Icc (-R_j) R_j
    have hbox_vol : volume Box_j = ENNReal.ofReal ((8 * (e : ℝ) * H) / ((X : ℝ) * (Z : ℝ) ^ 2)) := by
      dsimp [Box_j]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith)]
      congr 1
      dsimp [W_j, R_j]
      rw [pow_succ]
      have h2j_ne : ((2 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [h2j_ne, (by positivity : (X : ℝ) ≠ 0), (by positivity : (Z : ℝ) ≠ 0)]
      ring
    rcases max_choice x.1.natAbs x.2.natAbs with hdom1 | hdom2
    · have hX_abs : |(x.1 : ℝ)| = (X : ℝ) := by
        have h1 : X = x.1.natAbs := hdom1
        rw [h1]; simp
      let L₁ := shearLin (-(x.2 : ℝ)) 1 (x.1 : ℝ) 0
      have hdet1 : |(-(x.2 : ℝ)) * 0 - 1 * (x.1 : ℝ)| = (X : ℝ) := by
        rw [show (-(x.2 : ℝ)) * 0 - 1 * (x.1 : ℝ) = -(x.1 : ℝ) by ring, abs_neg, hX_abs]
      have hdet1_ne : (-(x.2 : ℝ)) * 0 - 1 * (x.1 : ℝ) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdet1; linarith
      have hsub1 : S_sh j ⊆ L₁ ⁻¹' Box_j := by
        intro η hη
        dsimp [L₁, Box_j]
        rw [Set.mem_preimage, shearLin_apply]
        have hf1_eq : -(x.2 : ℝ) * η.1 + (x.1 : ℝ) * η.2 = F1Real x η := by unfold F1Real; ring
        have h1_eq : 1 * η.1 + 0 * η.2 = η.1 := by ring
        rw [hf1_eq, h1_eq]
        exact ⟨abs_le.mp hη.2.2, abs_le.mp ((le_max_left _ _).trans (hnorm_Rj η hη))⟩
      calc volume (S_sh j)
          ≤ volume (L₁ ⁻¹' Box_j) := measure_mono hsub1
        _ = ENNReal.ofReal (1 / (X : ℝ)) *
              ENNReal.ofReal ((8 * (e : ℝ) * H) / ((X : ℝ) * (Z : ℝ) ^ 2)) := by
            rw [volume_preimage_shearLin hdet1_ne, hdet1, hbox_vol]
        _ = ENNReal.ofReal ((8 * (e : ℝ) * H) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    · have hX_abs : |(x.2 : ℝ)| = (X : ℝ) := by
        have h1 : X = x.2.natAbs := hdom2
        rw [h1]; simp
      let L₂ := shearLin (-(x.2 : ℝ)) 0 (x.1 : ℝ) 1
      have hdet2 : |(-(x.2 : ℝ)) * 1 - 0 * (x.1 : ℝ)| = (X : ℝ) := by
        rw [show (-(x.2 : ℝ)) * 1 - 0 * (x.1 : ℝ) = -(x.2 : ℝ) by ring, abs_neg, hX_abs]
      have hdet2_ne : (-(x.2 : ℝ)) * 1 - 0 * (x.1 : ℝ) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdet2; linarith
      have hsub2 : S_sh j ⊆ L₂ ⁻¹' Box_j := by
        intro η hη
        dsimp [L₂, Box_j]
        rw [Set.mem_preimage, shearLin_apply]
        have hf1_eq : -(x.2 : ℝ) * η.1 + (x.1 : ℝ) * η.2 = F1Real x η := by unfold F1Real; ring
        have h2_eq : 0 * η.1 + 1 * η.2 = η.2 := by ring
        rw [hf1_eq, h2_eq]
        exact ⟨abs_le.mp hη.2.2, abs_le.mp ((le_max_right _ _).trans (hnorm_Rj η hη))⟩
      calc volume (S_sh j)
          ≤ volume (L₂ ⁻¹' Box_j) := measure_mono hsub2
        _ = ENNReal.ofReal (1 / (X : ℝ)) *
              ENNReal.ofReal ((8 * (e : ℝ) * H) / ((X : ℝ) * (Z : ℝ) ^ 2)) := by
            rw [volume_preimage_shearLin hdet2_ne, hdet2, hbox_vol]
        _ = ENNReal.ofReal ((8 * (e : ℝ) * H) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hvol_le :
      volume Ω ≤
        ENNReal.ofReal ((64 * (e : ℝ) * H * Real.log B) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) := by
    calc volume Ω
        ≤ volume (⋃ j ∈ Finset.range K_j, S_sh j) := measure_mono hcov
      _ ≤ ∑ j ∈ Finset.range K_j, volume (S_sh j) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range K_j,
            ENNReal.ofReal ((8 * (e : ℝ) * H) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) :=
          Finset.sum_le_sum hsh_vol
      _ = ENNReal.ofReal (((K_j : ℕ) : ℝ) * ((8 * (e : ℝ) * H) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg K_j)]
      _ ≤ ENNReal.ofReal ((64 * (e : ℝ) * H * Real.log B) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hKj8 : ((K_j : ℕ) : ℝ) ≤ 8 * Real.log B := by linarith
          calc ((K_j : ℕ) : ℝ) * ((8 * (e : ℝ) * H) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2))
              ≤ (8 * Real.log B) * ((8 * (e : ℝ) * H) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right hKj8 (by positivity)
            _ = (64 * (e : ℝ) * H * Real.log B) / ((X : ℝ) ^ 2 * (Z : ℝ) ^ 2) := by ring
  rw [MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans
    (by rw [ENNReal.toReal_ofReal (by positivity)])

private lemma paramYSet_mono_H {R_y R_f H₁ H₂ : ℝ} (hH : H₁ ≤ H₂) (e : ℕ) (x z : ℤ × ℤ) :
    paramYSet R_y R_f H₁ e x z ⊆ paramYSet R_y R_f H₂ e x z := fun _ ⟨h1, h2, h3⟩ =>
  ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg e))⟩

private lemma volume_real_paramYSet_diff_le_packing {R_y R_f H₁ H₂ : ℝ}
    (hRy : 0 ≤ R_y) (hRf : 0 < R_f) (hH₁ : 0 < H₁) (hH : H₁ < H₂)
    {e N : ℕ} (he : 1 ≤ e) (hN : 1 ≤ N) (hpow : (H₂ / H₁) ^ N ≤ 4)
    {x z : ℤ × ℤ} (hx : 1 ≤ MaxNorm2 x) (hz : 1 ≤ MaxNorm2 z) :
    MeasureTheory.volume.real (paramYSet R_y R_f H₂ e x z) -
        MeasureTheory.volume.real (paramYSet R_y R_f H₁ e x z) ≤
      (1 / (N : ℝ)) * MeasureTheory.volume.real (paramYSet R_y R_f (4 * H₂) e x z) := by
  let S₁ := paramYSet R_y R_f H₁ e x z
  let S₂ := paramYSet R_y R_f H₂ e x z
  let S_big := paramYSet R_y R_f (4 * H₂) e x z
  let A := S₂ \ S₁
  have hS1_sub : S₁ ⊆ S₂ := paramYSet_mono_H hH.le e x z
  have hS1_meas : MeasurableSet S₁ := measurableSet_paramYSet R_y R_f H₁ e x z
  have hS2_meas : MeasurableSet S₂ := measurableSet_paramYSet R_y R_f H₂ e x z
  have hA_meas : MeasurableSet A := hS2_meas.diff hS1_meas
  have hS2_fin : volume S₂ ≠ ⊤ := volume_paramYSet_ne_top hRy hRf H₂ e hx hz
  have hSbig_fin : volume S_big ≠ ⊤ := volume_paramYSet_ne_top hRy hRf (4 * H₂) e hx hz
  have hdiff_eq : MeasureTheory.volume.real S₂ - MeasureTheory.volume.real S₁ =
      MeasureTheory.volume.real A :=
    (MeasureTheory.measureReal_sdiff hS1_sub hS1_meas hS2_fin).symm
  rw [hdiff_eq]
  let μ := Real.sqrt (H₂ / H₁)
  have hrat_gt1 : 1 < H₂ / H₁ := (one_lt_div hH₁).mpr hH
  have hμ_gt1 : 1 < μ := by
    dsimp [μ]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hrat_gt1
  have hμ_sq : μ ^ 2 = H₂ / H₁ := Real.sq_sqrt (by positivity)
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  let heightFn (η : ℝ × ℝ) : ℝ :=
    (MaxNorm2 x : ℝ) * realNorm2 η * (MaxNorm2 z : ℝ) *
      max (|F1Real x η| * (MaxNorm2 z : ℝ)) |F2Real x z η|
  have hheight_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ η : ℝ × ℝ,
      heightFn (r • η) = r ^ 2 * heightFn η := by
    intro r hr η
    dsimp [heightFn]
    rw [realNorm2_smul hr, abs_F1Real_smul hr, abs_F2Real_smul hr,
        mul_assoc r, ← mul_max_of_nonneg _ _ hr]
    ring
  have hA_bounds : ∀ η ∈ A,
      R_y < realNorm2 η ∧ R_f < |F1Real x η| ∧
        (e : ℝ) * H₁ < heightFn η ∧ heightFn η ≤ (e : ℝ) * H₂ := by
    intro η ⟨⟨h1, h2, h3⟩, hnot1⟩
    refine ⟨h1, h2, ?_, h3⟩
    by_contra hle
    exact hnot1 ⟨h1, h2, le_of_not_gt hle⟩
  have hsub_big : ∀ j ∈ Finset.range N, ((μ ^ j) • A) ⊆ S_big := by
    intro j hj ω hω
    rcases hω with ⟨η, hη, rfl⟩
    change (μ ^ j) • η ∈ S_big
    have hj_lt : j < N := Finset.mem_range.mp hj
    obtain ⟨h1, h2, _, h4⟩ := hA_bounds η hη
    have hμj_ge1 : 1 ≤ μ ^ j := one_le_pow₀ hμ_gt1.le
    have hμj_pos : 0 < μ ^ j := by positivity
    have hμ2j_le4 : (μ ^ j) ^ 2 ≤ 4 := by
      calc (μ ^ j) ^ 2 = (μ ^ 2) ^ j := by ring
        _ = (H₂ / H₁) ^ j := by rw [hμ_sq]
        _ ≤ (H₂ / H₁) ^ N := pow_le_pow_right₀ hrat_gt1.le hj_lt.le
        _ ≤ 4 := hpow
    refine ⟨?_, ?_, ?_⟩
    · rw [realNorm2_smul hμj_pos.le]
      exact lt_of_lt_of_le h1 (le_mul_of_one_le_left (le_trans hRy h1.le) hμj_ge1)
    · rw [abs_F1Real_smul hμj_pos.le]
      exact lt_of_lt_of_le h2 (le_mul_of_one_le_left (le_trans hRf.le h2.le) hμj_ge1)
    · change heightFn ((μ ^ j) • η) ≤ (e : ℝ) * (4 * H₂)
      rw [hheight_smul hμj_pos.le]
      calc (μ ^ j) ^ 2 * heightFn η
          ≤ 4 * ((e : ℝ) * H₂) :=
            mul_le_mul hμ2j_le4 h4
              (le_trans (mul_nonneg he_pos.le hH₁.le) (hA_bounds η hη).2.2.1.le)
              (by norm_num)
        _ = (e : ℝ) * (4 * H₂) := by ring
  have hdisj : ∀ j₁ ∈ Finset.range N, ∀ j₂ ∈ Finset.range N, j₁ ≠ j₂ →
      Disjoint ((μ ^ j₁) • A) ((μ ^ j₂) • A) := by
    have haux : ∀ {a b : ℕ}, a < b → Disjoint ((μ ^ a) • A) ((μ ^ b) • A) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro ω hωa hωb
      rcases hωa with ⟨η₁, hη₁, rfl⟩
      rcases hωb with ⟨η₂, hη₂, heq⟩
      dsimp only at heq
      have ha := hA_bounds η₁ hη₁
      have hb := hA_bounds η₂ hη₂
      have h1 : heightFn ((μ ^ a) • η₁) ≤ ((μ ^ a) ^ 2 * μ ^ 2) * ((e : ℝ) * H₁) := by
        rw [hheight_smul (by positivity)]
        calc (μ ^ a) ^ 2 * heightFn η₁
            ≤ (μ ^ a) ^ 2 * ((e : ℝ) * H₂) := mul_le_mul_of_nonneg_left ha.2.2.2 (by positivity)
          _ = ((μ ^ a) ^ 2 * (H₂ / H₁)) * ((e : ℝ) * H₁) := by
              field_simp [hH₁.ne']
          _ = ((μ ^ a) ^ 2 * μ ^ 2) * ((e : ℝ) * H₁) := by rw [hμ_sq]
      have h2 : (μ ^ b) ^ 2 * ((e : ℝ) * H₁) < heightFn ((μ ^ b) • η₂) := by
        rw [hheight_smul (by positivity)]
        exact mul_lt_mul_of_pos_left hb.2.2.1 (by positivity)
      have hpow_le : (μ ^ a) ^ 2 * μ ^ 2 ≤ (μ ^ b) ^ 2 := by
        have hab1 : 2 * a + 2 ≤ 2 * b := by omega
        calc (μ ^ a) ^ 2 * μ ^ 2 = μ ^ (a * 2) * μ ^ 2 := by rw [← pow_mul]
          _ = μ ^ (2 * a + 2) := by rw [mul_comm a 2, ← pow_add]
          _ ≤ μ ^ (2 * b) := pow_le_pow_right₀ hμ_gt1.le hab1
          _ = μ ^ (b * 2) := by rw [mul_comm 2 b]
          _ = (μ ^ b) ^ 2 := by rw [pow_mul]
      rw [heq] at h2
      have h3 : (μ ^ b) ^ 2 * ((e : ℝ) * H₁) < ((μ ^ a) ^ 2 * μ ^ 2) * ((e : ℝ) * H₁) :=
        h2.trans_le h1
      have h4 : ((μ ^ a) ^ 2 * μ ^ 2) * ((e : ℝ) * H₁) ≤ (μ ^ b) ^ 2 * ((e : ℝ) * H₁) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
      linarith
    intro j₁ _ j₂ _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux hlt
    · exact (haux hgt).symm
  have hsmul_meas : ∀ j : ℕ, MeasurableSet ((μ ^ j) • A) := by
    intro j
    have hpos : (μ ^ j) ≠ 0 := by positivity
    have heq : ((μ ^ j) • A) = (fun ω : ℝ × ℝ => (μ ^ j)⁻¹ • ω) ⁻¹' A := by
      ext ω
      constructor
      · intro hω
        rcases hω with ⟨η, hη, rfl⟩
        rw [Set.mem_preimage]
        dsimp only
        rwa [inv_smul_smul₀ hpos]
      · intro h
        exact ⟨(μ ^ j)⁻¹ • ω, h, smul_inv_smul₀ hpos ω⟩
    rw [heq]
    exact hA_meas.preimage (by fun_prop : Continuous fun ω : ℝ × ℝ => (μ ^ j)⁻¹ • ω).measurable
  have hsum_big :
      (N : ℝ) * MeasureTheory.volume.real A ≤ MeasureTheory.volume.real S_big := by
    have henn :
        (∑ j ∈ Finset.range N, volume ((μ ^ j) • A)) ≤ volume S_big := by
      rw [← measure_biUnion_finset hdisj (fun j _ => hsmul_meas j)]
      exact measure_mono (Set.iUnion₂_subset hsub_big)
    have hfin_j : ∀ j ∈ Finset.range N, volume ((μ ^ j) • A) ≠ ⊤ := fun j hj =>
      ne_top_of_le_ne_top hSbig_fin (measure_mono (hsub_big j hj))
    have hreal_sum :
        (∑ j ∈ Finset.range N, MeasureTheory.volume.real ((μ ^ j) • A)) ≤
          MeasureTheory.volume.real S_big := by
      simp only [MeasureTheory.measureReal_def]
      rw [← ENNReal.toReal_sum hfin_j]
      exact ENNReal.toReal_mono hSbig_fin henn
    calc (N : ℝ) * MeasureTheory.volume.real A
        = ∑ _j ∈ Finset.range N, MeasureTheory.volume.real A := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range N, MeasureTheory.volume.real ((μ ^ j) • A) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [volume_real_smul_R2]
          have h1 : (1 : ℝ) ≤ (μ ^ j) ^ 2 := one_le_pow₀ (one_le_pow₀ hμ_gt1.le)
          exact le_mul_of_one_le_left MeasureTheory.measureReal_nonneg h1
      _ ≤ MeasureTheory.volume.real S_big := hreal_sum
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [one_div, le_inv_mul_iff₀ hN_pos]
  exact hsum_big


/-! ### Subsection 3.3b: `2D` `y`-Möbius Identity, `SL₂(ℤ)` Shear Bijection & Tail Bound -/

private lemma sum_inv_sq_Ioc_le {A B_hi : ℕ} (hA : 1 ≤ A) :
    (∑ q ∈ Finset.Ioc A B_hi, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤ 1 / (A : ℝ) := by
  rcases lt_or_ge B_hi (A + 1) with hlt | hge
  · have hemp : Finset.Ioc A B_hi = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · have hpt : ∀ q ∈ Finset.Ioc A B_hi,
        (1 : ℝ) / ((q : ℝ) ^ 2) ≤
          (1 : ℝ) / (((q - 1 : ℕ) : ℝ)) - (1 : ℝ) / (q : ℝ) := by
      intro q hq
      have hq_gt : A < q := (Finset.mem_Ioc.mp hq).1
      have hq2 : 2 ≤ q := by omega
      have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
        have : 1 ≤ q - 1 := by omega
        exact_mod_cast this
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hdiff :
          (1 : ℝ) / (((q - 1 : ℕ) : ℝ)) - (1 : ℝ) / (q : ℝ) =
            1 / ((((q - 1 : ℕ) : ℝ)) * (q : ℝ)) := by
        field_simp [hqm1_pos.ne', hq_pos.ne']
        rw [hcast]; ring
      rw [hdiff]
      have hden2 : (((q - 1 : ℕ) : ℝ)) * (q : ℝ) ≤ (q : ℝ) ^ 2 := by
        rw [hcast]; nlinarith
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden2
    have htele : ∀ m : ℕ, A ≤ m →
        (∑ q ∈ Finset.Ioc A m, ((1 : ℝ) / (((q - 1 : ℕ) : ℝ)) - (1 : ℝ) / (q : ℝ))) =
          (1 : ℝ) / (A : ℝ) - (1 : ℝ) / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k _ ih =>
          have hIoc_eq : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hIoc_eq, Finset.sum_insert (by simp), ih]
          simp only [Nat.add_sub_cancel]; ring
    calc (∑ q ∈ Finset.Ioc A B_hi, (1 : ℝ) / ((q : ℝ) ^ 2))
        ≤ ∑ q ∈ Finset.Ioc A B_hi,
            ((1 : ℝ) / (((q - 1 : ℕ) : ℝ)) - (1 : ℝ) / (q : ℝ)) := Finset.sum_le_sum hpt
      _ = (1 : ℝ) / (A : ℝ) - (1 : ℝ) / (B_hi : ℝ) := htele B_hi (by omega)
      _ ≤ 1 / (A : ℝ) := by
          have : (0 : ℝ) ≤ (1 : ℝ) / (B_hi : ℝ) := by positivity
          linarith

private lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤ 2 := by
  rcases eq_zero_or_pos N with rfl | hN
  · simp
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
    rw [h1]
    have h2 := sum_inv_sq_Ioc_le (A := 1) (B_hi := N) le_rfl
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by norm_num]

private lemma sum_gcd_div_sq_Ioc_le {m L M : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (∑ ℓ ∈ Finset.Ioc L M, (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) ≤
      (2 * (m.divisors.card : ℝ)) / (L : ℝ) := by
  let S := Finset.Ioc L M
  have hpart : S = m.divisors.biUnion (fun g => S.filter (fun ℓ => Nat.gcd m ℓ = g)) := by
    ext ℓ
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hℓ => ⟨Nat.gcd m ℓ,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m ℓ, by omega⟩, hℓ, rfl⟩,
      fun ⟨_, _, hℓ, _⟩ => hℓ⟩
  have hdisj : ∀ g₁ ∈ m.divisors, ∀ g₂ ∈ m.divisors, g₁ ≠ g₂ →
      Disjoint (S.filter (fun ℓ => Nat.gcd m ℓ = g₁))
        (S.filter (fun ℓ => Nat.gcd m ℓ = g₂)) := by
    intro g₁ _ g₂ _ hne
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hg_bound : ∀ g ∈ m.divisors,
      (∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g),
        (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) ≤ 2 / (L : ℝ) := by
    intro g hg
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hm
    have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    have hcongr :
        (∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) =
          ∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (g : ℝ) / ((ℓ : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun ℓ hℓ => by rw [(Finset.mem_filter.mp hℓ).2]
    rw [hcongr]
    have hinj : Set.InjOn (fun q : ℕ => g * q) ((Finset.Ioc (L / g) (M / g)) : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hg1 h
    have hsub : S.filter (fun ℓ => Nat.gcd m ℓ = g) ⊆
        (Finset.Ioc (L / g) (M / g)).image (fun q => g * q) := by
      intro ℓ hℓ
      obtain ⟨hS, hgcd⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨hℓ_lo, hℓ_hi⟩ := Finset.mem_Ioc.mp hS
      have hdvd : g ∣ ℓ := hgcd ▸ Nat.gcd_dvd_right m ℓ
      let q := ℓ / g
      have hmul : g * q = ℓ := Nat.mul_div_cancel' hdvd
      have hq_lo : L / g < q := by
        rw [Nat.div_lt_iff_lt_mul hg1, mul_comm, hmul]; exact hℓ_lo
      have hq_hi : q ≤ M / g := (Nat.le_div_iff_mul_le hg1).mpr (by rw [mul_comm, hmul]; exact hℓ_hi)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_Ioc.mpr ⟨hq_lo, hq_hi⟩, hmul⟩
    have hto_q :
        (∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (g : ℝ) / ((ℓ : ℝ) ^ 2)) ≤
          ((1 : ℝ) / (g : ℝ)) * ∑ q ∈ Finset.Ioc (L / g) (M / g), (1 : ℝ) / ((q : ℝ) ^ 2) := by
      calc (∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (g : ℝ) / ((ℓ : ℝ) ^ 2))
          ≤ ∑ ℓ ∈ (Finset.Ioc (L / g) (M / g)).image (fun q => g * q),
              (g : ℝ) / ((ℓ : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ q ∈ Finset.Ioc (L / g) (M / g), (g : ℝ) / (((g * q : ℕ) : ℝ) ^ 2) :=
            Finset.sum_image hinj
        _ = ((1 : ℝ) / (g : ℝ)) * ∑ q ∈ Finset.Ioc (L / g) (M / g), (1 : ℝ) / ((q : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            push_cast; field_simp [hg_r.ne']
    rcases eq_zero_or_pos (L / g) with hdiv0 | hdiv_pos
    · have hL_lt_g : L < g := Nat.lt_of_div_eq_zero hg1 hdiv0
      have hLg_r : (L : ℝ) ≤ (g : ℝ) := by exact_mod_cast hL_lt_g.le
      have hIoc_eq : Finset.Ioc 0 (M / g) = Finset.Icc 1 (M / g) := by
        ext q; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      calc (∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (g : ℝ) / ((ℓ : ℝ) ^ 2))
          ≤ ((1 : ℝ) / (g : ℝ)) * ∑ q ∈ Finset.Icc 1 (M / g), (1 : ℝ) / ((q : ℝ) ^ 2) := by
            rw [← hIoc_eq, ← hdiv0]; exact hto_q
        _ ≤ ((1 : ℝ) / (g : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two _) (by positivity)
        _ = 2 / (g : ℝ) := by ring
        _ ≤ 2 / (L : ℝ) := div_le_div_of_nonneg_left (by norm_num) hL_pos hLg_r
    · have hdiv_ge : (L : ℝ) ≤ 2 * (g : ℝ) * ((L / g : ℕ) : ℝ) := by
        have hnat : L ≤ 2 * g * (L / g) := by
          have := Nat.lt_mul_div_succ L hg1
          have : L / g + 1 ≤ 2 * (L / g) := by omega
          nlinarith
        exact_mod_cast hnat
      have hdiv_r : (0 : ℝ) < ((L / g : ℕ) : ℝ) := by exact_mod_cast hdiv_pos
      calc (∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (g : ℝ) / ((ℓ : ℝ) ^ 2))
          ≤ ((1 : ℝ) / (g : ℝ)) * (1 / ((L / g : ℕ) : ℝ)) :=
            hto_q.trans (mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hdiv_pos) (by positivity))
        _ = 2 / (2 * (g : ℝ) * ((L / g : ℕ) : ℝ)) := by
            field_simp [hg_r.ne', hdiv_r.ne']
        _ ≤ 2 / (L : ℝ) := div_le_div_of_nonneg_left (by norm_num) hL_pos hdiv_ge
  change (∑ ℓ ∈ S, _) ≤ _
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  calc (∑ g ∈ m.divisors,
          ∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2))
      ≤ ∑ _g ∈ m.divisors, (2 / (L : ℝ)) := Finset.sum_le_sum hg_bound
    _ = (2 * (m.divisors.card : ℝ)) / (L : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_gcd_div_Icc_le {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    (∑ ℓ ∈ Finset.Icc 1 M, (Nat.gcd m ℓ : ℝ) / (ℓ : ℝ)) ≤
      (m.divisors.card : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
  let S := Finset.Icc 1 M
  have hpart : S = m.divisors.biUnion (fun g => S.filter (fun ℓ => Nat.gcd m ℓ = g)) := by
    ext ℓ
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hℓ => ⟨Nat.gcd m ℓ,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m ℓ, by omega⟩, hℓ, rfl⟩,
      fun ⟨_, _, hℓ, _⟩ => hℓ⟩
  have hdisj : ∀ g₁ ∈ m.divisors, ∀ g₂ ∈ m.divisors, g₁ ≠ g₂ →
      Disjoint (S.filter (fun ℓ => Nat.gcd m ℓ = g₁))
        (S.filter (fun ℓ => Nat.gcd m ℓ = g₂)) := by
    intro g₁ _ g₂ _ hne
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hg_bound : ∀ g ∈ m.divisors,
      (∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (Nat.gcd m ℓ : ℝ) / (ℓ : ℝ)) ≤
        ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
    intro g hg
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hm
    have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    have hcongr :
        (∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (Nat.gcd m ℓ : ℝ) / (ℓ : ℝ)) =
          ∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (g : ℝ) / (ℓ : ℝ) :=
      Finset.sum_congr rfl fun ℓ hℓ => by rw [(Finset.mem_filter.mp hℓ).2]
    rw [hcongr]
    have hinj : Set.InjOn (fun q : ℕ => g * q) ((Finset.Icc 1 M) : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hg1 h
    have hsub : S.filter (fun ℓ => Nat.gcd m ℓ = g) ⊆ (Finset.Icc 1 M).image (fun q => g * q) := by
      intro ℓ hℓ
      obtain ⟨hS, hgcd⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨hℓ_lo, hℓ_hi⟩ := Finset.mem_Icc.mp hS
      have hdvd : g ∣ ℓ := hgcd ▸ Nat.gcd_dvd_right m ℓ
      let q := ℓ / g
      have hmul : g * q = ℓ := Nat.mul_div_cancel' hdvd
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hℓ_lo hdvd) hg1
      have hqM : q ≤ M := (Nat.div_le_self ℓ g).trans hℓ_hi
      exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqM⟩, hmul⟩
    calc (∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (g : ℝ) / (ℓ : ℝ))
        ≤ ∑ ℓ ∈ (Finset.Icc 1 M).image (fun q => g * q), (g : ℝ) / (ℓ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ q ∈ Finset.Icc 1 M, (g : ℝ) / ((g * q : ℕ) : ℝ) := Finset.sum_image hinj
      _ = ∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          push_cast; field_simp [hg_r.ne']
      _ ≤ ((Nat.log 2 M + 1 : ℕ) : ℝ) := sum_inv_Icc_le_local hM
  change (∑ ℓ ∈ S, _) ≤ _
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  calc (∑ g ∈ m.divisors,
          ∑ ℓ ∈ S.filter (fun ℓ => Nat.gcd m ℓ = g), (Nat.gcd m ℓ : ℝ) / (ℓ : ℝ))
      ≤ ∑ _g ∈ m.divisors, ((Nat.log 2 M + 1 : ℕ) : ℝ) := Finset.sum_le_sum hg_bound
    _ = (m.divisors.card : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private def shavedYDivFinset (B : ℝ) (e m ℓ : ℕ) (x z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (shavedYSublatticeFinset B e m x z).filter fun y => (ℓ : ℤ) ∣ y.1 ∧ (ℓ : ℤ) ∣ y.2

private lemma card_shavedYPrimFinset_eq_mobius_sum {B : ℝ} (hB : Real.exp 32 ≤ B)
    (e m : ℕ) {x z : ℤ × ℤ} (hx : 1 ≤ MaxNorm2 x) :
    ((shavedYPrimFinset B e m x z).card : ℝ) =
      ∑ ℓ ∈ Finset.Icc 1 (Nat.floor B),
        (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ) := by
  let S := shavedYSublatticeFinset B e m x z
  let L_all := Finset.Icc (1 : ℕ) (Nat.floor B)
  have hKd1 : 1 ≤ K_diag B := K_diag_ge_one_local hB
  have hmob_id : ∀ y ∈ S,
      (if Int.gcd y.1 y.2 = 1 then (1 : ℝ) else 0) =
        ∑ ℓ ∈ L_all,
          if (ℓ : ℤ) ∣ y.1 ∧ (ℓ : ℤ) ∣ y.2 then (ArithmeticFunction.moebius ℓ : ℝ) else 0 := by
    intro y hy
    obtain ⟨hy_box, hY_gt, _, _, _⟩ := Finset.mem_filter.mp hy
    have hY_pos : 1 ≤ MaxNorm2 y := by
      have : 1 ≤ K_diag B * MaxNorm2 x := Nat.mul_pos hKd1 hx
      omega
    have hY_hi : MaxNorm2 y ≤ Nat.floor B := mem_intBox2_iff.mp hy_box
    set g := Int.gcd y.1 y.2
    have hg_pos : 1 ≤ g := by
      rcases max_choice y.1.natAbs y.2.natAbs with hm | hm
      · have h1 : 1 ≤ y.1.natAbs := by unfold MaxNorm2 at hY_pos; omega
        exact Nat.gcd_pos_of_pos_left _ h1
      · have h2 : 1 ≤ y.2.natAbs := by unfold MaxNorm2 at hY_pos; omega
        exact Nat.gcd_pos_of_pos_right _ h2
    have hg_hi : g ≤ Nat.floor B := by
      rcases max_choice y.1.natAbs y.2.natAbs with hm | hm
      · have h1 : 1 ≤ y.1.natAbs := by unfold MaxNorm2 at hY_pos; omega
        have hg_le : g ≤ y.1.natAbs := Nat.le_of_dvd h1 (Nat.gcd_dvd_left _ _)
        exact (hg_le.trans (le_max_left _ _)).trans hY_hi
      · have h2 : 1 ≤ y.2.natAbs := by unfold MaxNorm2 at hY_pos; omega
        have hg_le : g ≤ y.2.natAbs := Nat.le_of_dvd h2 (Nat.gcd_dvd_right _ _)
        exact (hg_le.trans (le_max_right _ _)).trans hY_hi
    have hfilt_eq : L_all.filter (fun ℓ : ℕ => (ℓ : ℤ) ∣ y.1 ∧ (ℓ : ℤ) ∣ y.2) = g.divisors := by
      ext ℓ
      simp only [L_all, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, h1, h2⟩
        have hd1 : ℓ ∣ y.1.natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h1)
        have hd2 : ℓ ∣ y.2.natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h2)
        exact ⟨Nat.dvd_gcd hd1 hd2, by omega⟩
      · rintro ⟨hdvd, _⟩
        have h1 : ℓ ∣ y.1.natAbs := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
        have h2 : ℓ ∣ y.2.natAbs := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hg_pos, (Nat.le_of_dvd hg_pos hdvd).trans hg_hi⟩,
          Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h1),
          Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h2)⟩
    rw [← Finset.sum_filter, hfilt_eq]
    have hmz :=
      congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
    have hc := congrArg (Int.cast (R := ℝ)) hmz
    by_cases hg1 : g = 1
    · simp only [hg1, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc.symm
    · simp only [hg1, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc.symm
  calc ((shavedYPrimFinset B e m x z).card : ℝ)
      = ∑ y ∈ S, (if Int.gcd y.1 y.2 = 1 then (1 : ℝ) else 0) := by
        unfold shavedYPrimFinset
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ y ∈ S, ∑ ℓ ∈ L_all,
          if (ℓ : ℤ) ∣ y.1 ∧ (ℓ : ℤ) ∣ y.2 then (ArithmeticFunction.moebius ℓ : ℝ) else 0 :=
        Finset.sum_congr rfl hmob_id
    _ = ∑ ℓ ∈ L_all, ∑ y ∈ S,
          if (ℓ : ℤ) ∣ y.1 ∧ (ℓ : ℤ) ∣ y.2 then (ArithmeticFunction.moebius ℓ : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ ℓ ∈ L_all,
          (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ) := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        unfold shavedYDivFinset
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private def yCoordMap (x v : ℤ × ℤ) (ℓ m' : ℕ) (tu : ℤ × ℤ) : ℤ × ℤ :=
  ((ℓ : ℤ) * (tu.1 * x.1 + (m' : ℤ) * tu.2 * v.1),
   (ℓ : ℤ) * (tu.1 * x.2 + (m' : ℤ) * tu.2 * v.2))

private def yShearLin (x v : ℤ × ℤ) (ℓ m' : ℕ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  shearLin ((ℓ : ℝ) * (x.1 : ℝ)) ((ℓ : ℝ) * (x.2 : ℝ))
    ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ)) ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ))

private def yTauSlice (B : ℝ) (e ℓ m' : ℕ) (x z : ℤ × ℤ) (u : ℝ) : Set ℝ :=
  let v := bezoutPartner x
  let X := (MaxNorm2 x : ℝ)
  let Z := (MaxNorm2 z : ℝ)
  let H_lim := ((e : ℝ) * (Nat.floor B : ℝ)) / (X * Z)
  tauSliceSet
    ((ℓ : ℝ) * (x.1 : ℝ)) ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)
    ((ℓ : ℝ) * (x.2 : ℝ)) ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)
    ((ℓ : ℝ) * (sQuad z x : ℝ)) ((ℓ : ℝ) * (m' : ℝ) * (F2Int x v z : ℝ) * u)
    ((K_diag B : ℝ) * X) ((ℓ : ℝ) * (m' : ℝ) * |u| * Z) H_lim H_lim

private lemma yShearLin_mem_paramYSet_iff {R_y R_f H : ℝ} (e ℓ m' : ℕ)
    {x z : ℤ × ℤ} (hx_cop : Int.gcd x.1 x.2 = 1) (hx1 : 1 ≤ MaxNorm2 x) (hz1 : 1 ≤ MaxNorm2 z)
    (τ u : ℝ) :
    yShearLin x (bezoutPartner x) ℓ m' (τ, u) ∈ paramYSet R_y R_f H e x z ↔
      R_f < (ℓ : ℝ) * (m' : ℝ) * |u| ∧
      τ ∈ tauSliceSet
        ((ℓ : ℝ) * (x.1 : ℝ)) ((ℓ : ℝ) * (m' : ℝ) * ((bezoutPartner x).1 : ℝ) * u)
        ((ℓ : ℝ) * (x.2 : ℝ)) ((ℓ : ℝ) * (m' : ℝ) * ((bezoutPartner x).2 : ℝ) * u)
        ((ℓ : ℝ) * (sQuad z x : ℝ)) ((ℓ : ℝ) * (m' : ℝ) * (F2Int x (bezoutPartner x) z : ℝ) * u)
        R_y ((ℓ : ℝ) * (m' : ℝ) * |u| * (MaxNorm2 z : ℝ))
        (((e : ℝ) * H) / ((MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ)))
        (((e : ℝ) * H) / ((MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ))) := by
  set v := bezoutPartner x
  have hdet : F1Int x v = 1 := F1Int_bezoutPartner hx_cop
  have hdet_r : (x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ) = 1 := by
    have : ((F1Int x v : ℤ) : ℝ) = 1 := by rw [hdet]; norm_num
    unfold F1Int at this; push_cast at this; exact this
  set η := yShearLin x v ℓ m' (τ, u)
  have hη_eq : η = ((ℓ : ℝ) * (x.1 : ℝ) * τ + (ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u,
      (ℓ : ℝ) * (x.2 : ℝ) * τ + (ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u) := by
    dsimp [η, yShearLin]; rw [shearLin_apply]
  have hF1 : F1Real x η = (ℓ : ℝ) * (m' : ℝ) * u := by
    rw [hη_eq]; unfold F1Real; dsimp
    calc (x.1 : ℝ) * ((ℓ : ℝ) * (x.2 : ℝ) * τ + (ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u) -
            (x.2 : ℝ) * ((ℓ : ℝ) * (x.1 : ℝ) * τ + (ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)
        = (ℓ : ℝ) * (m' : ℝ) * u * ((x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ)) := by ring
      _ = (ℓ : ℝ) * (m' : ℝ) * u := by rw [hdet_r]; ring
  have habsF1 : |F1Real x η| = (ℓ : ℝ) * (m' : ℝ) * |u| := by
    rw [hF1, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ),
        abs_of_nonneg (Nat.cast_nonneg m')]
  have hF2 : F2Real x z η =
      ((ℓ : ℝ) * (sQuad z x : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (F2Int x v z : ℝ) * u) := by
    rw [hη_eq]; unfold F2Real sQuad F2Int; dsimp; push_cast; ring
  have hnorm : realNorm2 η =
      max |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)|
        |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| := by
    rw [hη_eq]; rfl
  have hXZ_pos : (0 : ℝ) < (MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ) := by
    have : (0 : ℝ) < (MaxNorm2 x : ℝ) := by exact_mod_cast hx1
    have : (0 : ℝ) < (MaxNorm2 z : ℝ) := by exact_mod_cast hz1
    positivity
  unfold paramYSet tauSliceSet
  change (R_y < realNorm2 η ∧ R_f < |F1Real x η| ∧
      (MaxNorm2 x : ℝ) * realNorm2 η * (MaxNorm2 z : ℝ) *
        max (|F1Real x η| * (MaxNorm2 z : ℝ)) |F2Real x z η| ≤ (e : ℝ) * H) ↔
    (R_f < (ℓ : ℝ) * (m' : ℝ) * |u| ∧
      (R_y < max |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)|
          |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| ∧
        max |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)|
          |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| *
            ((ℓ : ℝ) * (m' : ℝ) * |u| * (MaxNorm2 z : ℝ)) ≤
          ((e : ℝ) * H) / ((MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ)) ∧
        max |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)|
          |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| *
            |((ℓ : ℝ) * (sQuad z x : ℝ)) * τ +
              ((ℓ : ℝ) * (m' : ℝ) * (F2Int x v z : ℝ) * u)| ≤
          ((e : ℝ) * H) / ((MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ))))
  rw [hnorm, habsF1, hF2]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h3' :
        max |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)|
            |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| *
          max ((ℓ : ℝ) * (m' : ℝ) * |u| * (MaxNorm2 z : ℝ))
            |((ℓ : ℝ) * (sQuad z x : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (F2Int x v z : ℝ) * u)| ≤
        ((e : ℝ) * H) / ((MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ)) := by
      rw [le_div_iff₀ hXZ_pos]; linarith
    have hnn_m : 0 ≤ max |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)|
        |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    exact ⟨h2, h1,
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hnn_m).trans h3',
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hnn_m).trans h3'⟩
  · rintro ⟨h2, h1, h3a, h3b⟩
    refine ⟨h1, h2, ?_⟩
    have hnn_m : 0 ≤ max |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)|
        |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    have hmax_le :
        max |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)|
            |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| *
          max ((ℓ : ℝ) * (m' : ℝ) * |u| * (MaxNorm2 z : ℝ))
            |((ℓ : ℝ) * (sQuad z x : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (F2Int x v z : ℝ) * u)| ≤
        ((e : ℝ) * H) / ((MaxNorm2 x : ℝ) * (MaxNorm2 z : ℝ)) := by
      rw [mul_max_of_nonneg _ _ hnn_m]; exact max_le h3a h3b
    have := (le_div_iff₀ hXZ_pos).mp hmax_le
    linarith

private lemma yTauSlice_subset_Icc {B : ℝ} (hB : Real.exp 32 ≤ B)
    {e ℓ m' : ℕ} (hℓ : 1 ≤ ℓ)
    {x z : ℤ × ℤ} (hx_cop : Int.gcd x.1 x.2 = 1) (hx1 : 1 ≤ MaxNorm2 x) (hz1 : 1 ≤ MaxNorm2 z)
    {u : ℝ} (hu : (K_w B : ℝ) * (e : ℝ) < (ℓ : ℝ) * (m' : ℝ) * |u|) :
    yTauSlice B e ℓ m' x z u ⊆
      Set.Icc (-((2 * Nat.floor B * MaxNorm2 x : ℕ) : ℝ))
        ((2 * Nat.floor B * MaxNorm2 x : ℕ) : ℝ) := by
  intro τ hτ
  have hmem := (yShearLin_mem_paramYSet_iff (R_y := (K_diag B : ℝ) * (MaxNorm2 x : ℝ))
    (R_f := (K_w B : ℝ) * (e : ℝ)) (H := (Nat.floor B : ℝ)) e ℓ m' hx_cop hx1 hz1 τ u).mpr
    ⟨hu, hτ⟩
  set v := bezoutPartner x
  set η := yShearLin x v ℓ m' (τ, u)
  obtain ⟨_, hF1_gt, hH⟩ := hmem
  have hKw1 : (1 : ℝ) ≤ (K_w B : ℝ) := by exact_mod_cast (K_w_ge_one_local hB)
  have hX1 : (1 : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast hx1
  have hZ1 : (1 : ℝ) ≤ (MaxNorm2 z : ℝ) := by exact_mod_cast hz1
  have hf1_ge_e : (e : ℝ) < |F1Real x η| :=
    lt_of_le_of_lt (le_mul_of_one_le_left (Nat.cast_nonneg e) hKw1) hF1_gt
  have hnorm_nn : 0 ≤ realNorm2 η := le_trans (abs_nonneg η.1) (le_max_left _ _)
  have hnorm_le : realNorm2 η ≤ (Nat.floor B : ℝ) := by
    have hf1_pos : 0 < |F1Real x η| := lt_of_le_of_lt (Nat.cast_nonneg e) hf1_ge_e
    have hmul : realNorm2 η * |F1Real x η| ≤ (Nat.floor B : ℝ) * |F1Real x η| := by
      calc realNorm2 η * |F1Real x η|
          = 1 * realNorm2 η * 1 * (|F1Real x η| * 1) := by ring
        _ ≤ (MaxNorm2 x : ℝ) * realNorm2 η * (MaxNorm2 z : ℝ) *
              (|F1Real x η| * (MaxNorm2 z : ℝ)) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_right hX1 hnorm_nn) hZ1 zero_le_one (by positivity))
              (mul_le_mul le_rfl hZ1 zero_le_one hf1_pos.le)
              (by positivity) (by positivity)
        _ ≤ (MaxNorm2 x : ℝ) * realNorm2 η * (MaxNorm2 z : ℝ) *
              max (|F1Real x η| * (MaxNorm2 z : ℝ)) |F2Real x z η| :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ ≤ (e : ℝ) * (Nat.floor B : ℝ) := hH
        _ ≤ |F1Real x η| * (Nat.floor B : ℝ) :=
            mul_le_mul_of_nonneg_right hf1_ge_e.le (Nat.cast_nonneg _)
        _ = (Nat.floor B : ℝ) * |F1Real x η| := by ring
    exact le_of_mul_le_mul_right hmul hf1_pos
  have hdet : F1Int x v = 1 := F1Int_bezoutPartner hx_cop
  have hdet_r : (x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ) = 1 := by
    have : ((F1Int x v : ℤ) : ℝ) = 1 := by rw [hdet]; norm_num
    unfold F1Int at this; push_cast at this; exact this
  have hτ_eq : (ℓ : ℝ) * τ = η.1 * (v.2 : ℝ) - η.2 * (v.1 : ℝ) := by
    have hη_eq : η = ((ℓ : ℝ) * (x.1 : ℝ) * τ + (ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u,
        (ℓ : ℝ) * (x.2 : ℝ) * τ + (ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u) := by
      dsimp [η, yShearLin]; rw [shearLin_apply]
    rw [hη_eq]; dsimp
    symm
    calc ((ℓ : ℝ) * (x.1 : ℝ) * τ + (ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u) * (v.2 : ℝ) -
            ((ℓ : ℝ) * (x.2 : ℝ) * τ + (ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u) * (v.1 : ℝ)
        = (ℓ : ℝ) * τ * ((x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ)) := by ring
      _ = (ℓ : ℝ) * τ := by rw [hdet_r]; ring
  have hv_le : MaxNorm2 v ≤ MaxNorm2 x := maxNorm2_bezoutPartner_le hx_cop
  have hv1 : |(v.1 : ℝ)| ≤ (MaxNorm2 x : ℝ) := by
    have : v.1.natAbs ≤ MaxNorm2 x := (le_max_left _ _).trans hv_le
    have hr : (v.1.natAbs : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast this
    simpa using hr
  have hv2 : |(v.2 : ℝ)| ≤ (MaxNorm2 x : ℝ) := by
    have : v.2.natAbs ≤ MaxNorm2 x := (le_max_right _ _).trans hv_le
    have hr : (v.2.natAbs : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast this
    simpa using hr
  have hℓ_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have habs_τ : |τ| ≤ ((2 * Nat.floor B * MaxNorm2 x : ℕ) : ℝ) := by
    calc |τ| = 1 * |τ| := (one_mul _).symm
      _ ≤ (ℓ : ℝ) * |τ| := mul_le_mul_of_nonneg_right hℓ_r (abs_nonneg τ)
      _ = |(ℓ : ℝ) * τ| := by rw [abs_mul, abs_of_nonneg (le_trans zero_le_one hℓ_r)]
      _ = |η.1 * (v.2 : ℝ) - η.2 * (v.1 : ℝ)| := by rw [hτ_eq]
      _ ≤ |η.1 * (v.2 : ℝ)| + |η.2 * (v.1 : ℝ)| := abs_sub _ _
      _ = |η.1| * |(v.2 : ℝ)| + |η.2| * |(v.1 : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ (Nat.floor B : ℝ) * (MaxNorm2 x : ℝ) + (Nat.floor B : ℝ) * (MaxNorm2 x : ℝ) :=
          add_le_add
            (mul_le_mul ((le_max_left _ _).trans hnorm_le) hv2 (abs_nonneg _) (Nat.cast_nonneg _))
            (mul_le_mul ((le_max_right _ _).trans hnorm_le) hv1 (abs_nonneg _) (Nat.cast_nonneg _))
      _ = ((2 * Nat.floor B * MaxNorm2 x : ℕ) : ℝ) := by push_cast; ring
  exact abs_le.mp habs_τ

private lemma volume_real_yTauSlice_le {B : ℝ}
    {e ℓ m' : ℕ} (hℓ : 1 ≤ ℓ) (hm' : 1 ≤ m')
    {x z : ℤ × ℤ} (hx1 : 1 ≤ MaxNorm2 x) (hz1 : 1 ≤ MaxNorm2 z)
    {u : ℝ} (hu : 0 < |u|) :
    MeasureTheory.volume.real (yTauSlice B e ℓ m' x z u) ≤
      (2 * (e : ℝ) * (Nat.floor B : ℝ)) /
        ((ℓ : ℝ) ^ 2 * (m' : ℝ) * |u| * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
  let v := bezoutPartner x
  let X := (MaxNorm2 x : ℝ)
  let Z := (MaxNorm2 z : ℝ)
  have hX_pos : 0 < X := by dsimp [X]; exact_mod_cast hx1
  have hZ_pos : 0 < Z := by dsimp [Z]; exact_mod_cast hz1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  let R_max : ℝ := ((e : ℝ) * (Nat.floor B : ℝ)) /
    ((ℓ : ℝ) * (m' : ℝ) * |u| * X * Z ^ 2)
  have hR_nn : 0 ≤ R_max := by dsimp [R_max]; positivity
  have hnorm_le : ∀ τ ∈ yTauSlice B e ℓ m' x z u,
      max |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)|
        |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| ≤ R_max := by
    intro τ ⟨_, h2, _⟩
    dsimp [R_max]
    rw [le_div_iff₀ (by positivity)]
    calc max |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)|
            |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| *
          ((ℓ : ℝ) * (m' : ℝ) * |u| * X * Z ^ 2)
        = (max |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)|
            |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| *
            ((ℓ : ℝ) * (m' : ℝ) * |u| * Z)) * (X * Z) := by ring
      _ ≤ (((e : ℝ) * (Nat.floor B : ℝ)) / (X * Z)) * (X * Z) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (e : ℝ) * (Nat.floor B : ℝ) := div_mul_cancel₀ _ (by positivity)
  have hlin_vol : ∀ (a b : ℝ), |a| = (ℓ : ℝ) * X →
      MeasureTheory.volume.real { τ : ℝ | |a * τ + b| ≤ R_max } ≤
        (2 * R_max) / ((ℓ : ℝ) * X) := by
    intro a b ha
    have ha_pos : 0 < |a| := by rw [ha]; positivity
    have ha_ne : a ≠ 0 := abs_pos.mp ha_pos
    let L_lo := -(b / a) - R_max / |a|
    let L_hi := -(b / a) + R_max / |a|
    have hsub : { τ : ℝ | |a * τ + b| ≤ R_max } ⊆ Set.Icc L_lo L_hi := by
      intro τ hτ
      have hfac : a * τ + b = a * (τ + b / a) := by field_simp [ha_ne]
      have habs : |a| * |τ + b / a| ≤ R_max := by
        rw [← abs_mul, ← hfac]; exact hτ
      have hdiv : |τ + b / a| ≤ R_max / |a| := (le_div_iff₀' ha_pos).mpr habs
      obtain ⟨h1, h2⟩ := abs_le.mp hdiv
      exact ⟨by dsimp [L_lo]; linarith, by dsimp [L_hi]; linarith⟩
    have hfin : volume (Set.Icc L_lo L_hi) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hmono := MeasureTheory.measureReal_mono hsub hfin
    have hlen : L_hi - L_lo = (2 * R_max) / ((ℓ : ℝ) * X) := by
      dsimp [L_lo, L_hi]; rw [ha]; ring
    rw [Real.volume_real_Icc, hlen, max_eq_left (by positivity)] at hmono
    exact hmono
  rcases max_choice x.1.natAbs x.2.natAbs with hdom1 | hdom2
  · have ha1 : |(ℓ : ℝ) * (x.1 : ℝ)| = (ℓ : ℝ) * X := by
      rw [abs_mul, abs_of_pos hℓ_pos]
      congr 1; dsimp [X]; unfold MaxNorm2; rw [hdom1]; simp
    have hsub1 : yTauSlice B e ℓ m' x z u ⊆
        { τ : ℝ | |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)| ≤ R_max } :=
      fun τ hτ => (le_max_left _ _).trans (hnorm_le τ hτ)
    have hfin1 : volume
        { τ : ℝ | |((ℓ : ℝ) * (x.1 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u)| ≤ R_max } ≠ ⊤ := by
      let a := (ℓ : ℝ) * (x.1 : ℝ)
      let b := (ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u
      have ha_pos : 0 < |a| := by dsimp [a]; rw [ha1]; positivity
      have ha_ne : a ≠ 0 := abs_pos.mp ha_pos
      let I_box : Set ℝ := Set.Icc (-(b / a) - R_max / |a|) (-(b / a) + R_max / |a|)
      have hIfin : volume I_box ≠ ⊤ := by dsimp [I_box]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      refine ne_top_of_le_ne_top hIfin (measure_mono fun τ hτ => ?_)
      have hfac : a * τ + b = a * (τ + b / a) := by field_simp [ha_ne]
      have hdiv : |τ + b / a| ≤ R_max / |a| :=
        (le_div_iff₀' ha_pos).mpr (by rw [← abs_mul, ← hfac]; exact hτ)
      obtain ⟨h1, h2⟩ := abs_le.mp hdiv
      exact ⟨by linarith, by linarith⟩
    calc MeasureTheory.volume.real (yTauSlice B e ℓ m' x z u)
        ≤ (2 * R_max) / ((ℓ : ℝ) * X) :=
          (MeasureTheory.measureReal_mono hsub1 hfin1).trans (hlin_vol _ _ ha1)
      _ = (2 * (e : ℝ) * (Nat.floor B : ℝ)) /
            ((ℓ : ℝ) ^ 2 * (m' : ℝ) * |u| * X ^ 2 * Z ^ 2) := by
          dsimp [R_max]; field_simp [hℓ_pos.ne', hm'_pos.ne', hu.ne', hX_pos.ne', hZ_pos.ne']
  · have ha2 : |(ℓ : ℝ) * (x.2 : ℝ)| = (ℓ : ℝ) * X := by
      rw [abs_mul, abs_of_pos hℓ_pos]
      congr 1; dsimp [X]; unfold MaxNorm2; rw [hdom2]; simp
    have hsub2 : yTauSlice B e ℓ m' x z u ⊆
        { τ : ℝ | |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| ≤ R_max } :=
      fun τ hτ => (le_max_right _ _).trans (hnorm_le τ hτ)
    have hfin2 : volume
        { τ : ℝ | |((ℓ : ℝ) * (x.2 : ℝ)) * τ + ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u)| ≤ R_max } ≠ ⊤ := by
      let a := (ℓ : ℝ) * (x.2 : ℝ)
      let b := (ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u
      have ha_pos : 0 < |a| := by dsimp [a]; rw [ha2]; positivity
      have ha_ne : a ≠ 0 := abs_pos.mp ha_pos
      let I_box : Set ℝ := Set.Icc (-(b / a) - R_max / |a|) (-(b / a) + R_max / |a|)
      have hIfin : volume I_box ≠ ⊤ := by dsimp [I_box]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      refine ne_top_of_le_ne_top hIfin (measure_mono fun τ hτ => ?_)
      have hfac : a * τ + b = a * (τ + b / a) := by field_simp [ha_ne]
      have hdiv : |τ + b / a| ≤ R_max / |a| :=
        (le_div_iff₀' ha_pos).mpr (by rw [← abs_mul, ← hfac]; exact hτ)
      obtain ⟨h1, h2⟩ := abs_le.mp hdiv
      exact ⟨by linarith, by linarith⟩
    calc MeasureTheory.volume.real (yTauSlice B e ℓ m' x z u)
        ≤ (2 * R_max) / ((ℓ : ℝ) * X) :=
          (MeasureTheory.measureReal_mono hsub2 hfin2).trans (hlin_vol _ _ ha2)
      _ = (2 * (e : ℝ) * (Nat.floor B : ℝ)) /
            ((ℓ : ℝ) ^ 2 * (m' : ℝ) * |u| * X ^ 2 * Z ^ 2) := by
          dsimp [R_max]; field_simp [hℓ_pos.ne', hm'_pos.ne', hu.ne', hX_pos.ne', hZ_pos.ne']

private def yActiveUSet (B : ℝ) (e ℓ m' : ℕ) (x z : ℤ × ℤ) : Finset ℤ :=
  let U_hi := (e * Nat.floor B) / (K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2)
  (Finset.Icc (-(U_hi : ℤ)) (U_hi : ℤ)).filter fun u => K_w B * e < ℓ * m' * u.natAbs

private lemma card_yActiveUSet_le {B : ℝ} (e ℓ m' : ℕ) (x z : ℤ × ℤ) :
    (yActiveUSet B e ℓ m' x z).card ≤
      2 * ((e * Nat.floor B) / (K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2)) := by
  let U_hi := (e * Nat.floor B) / (K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2)
  have hsub : yActiveUSet B e ℓ m' x z ⊆
      (Finset.Icc (-(U_hi : ℤ)) (-1 : ℤ)) ∪ (Finset.Icc (1 : ℤ) (U_hi : ℤ)) := by
    intro u hu
    obtain ⟨hIcc, hgt⟩ := Finset.mem_filter.mp hu
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIcc
    have hu_ne0 : u ≠ 0 := by
      rintro rfl; simp at hgt
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  calc (yActiveUSet B e ℓ m' x z).card
      ≤ ((Finset.Icc (-(U_hi : ℤ)) (-1 : ℤ)) ∪ (Finset.Icc (1 : ℤ) (U_hi : ℤ))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc (-(U_hi : ℤ)) (-1 : ℤ)).card + (Finset.Icc (1 : ℤ) (U_hi : ℤ)).card :=
        Finset.card_union_le _ _
    _ = 2 * U_hi := by
        rw [Int.card_Icc, Int.card_Icc]
        omega

private lemma card_shavedYDivFinset_eq_sum_intTau {B : ℝ} (hB : Real.exp 32 ≤ B)
    {e m ℓ : ℕ} (he : 1 ≤ e) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {x z : ℤ × ℤ} (hx_cop : Int.gcd x.1 x.2 = 1) (hx1 : 1 ≤ MaxNorm2 x) (hz1 : 1 ≤ MaxNorm2 z) :
    let m' := m / Nat.gcd m ℓ
    let T_box := 2 * Nat.floor B * MaxNorm2 x
    (shavedYDivFinset B e m ℓ x z).card =
      ∑ u ∈ yActiveUSet B e ℓ m' x z,
        ((Finset.Icc (-(T_box : ℤ)) (T_box : ℤ)).filter
          (fun t : ℤ => (t : ℝ) ∈ yTauSlice B e ℓ m' x z (u : ℝ))).card := by
  set g := Nat.gcd m ℓ
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left ℓ hm
  set m' := m / g
  have hgm' : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m ℓ)
  have hm'1 : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m ℓ)) hg1
  set ℓ' := ℓ / g
  have hgℓ' : g * ℓ' = ℓ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m ℓ)
  have hcop_m'ℓ' : Nat.Coprime m' ℓ' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_mul_eq_mul_left hg1
    rw [← Nat.gcd_mul_left, hgm', hgℓ', mul_one]
  set v := bezoutPartner x
  have hdet : F1Int x v = 1 := F1Int_bezoutPartner hx_cop
  have hv_le : MaxNorm2 v ≤ MaxNorm2 x := maxNorm2_bezoutPartner_le hx_cop
  let T_box := 2 * Nat.floor B * MaxNorm2 x
  let Fib_t (u : ℤ) : Finset ℤ :=
    (Finset.Icc (-(T_box : ℤ)) (T_box : ℤ)).filter
      (fun t : ℤ => (t : ℝ) ∈ yTauSlice B e ℓ m' x z (u : ℝ))
  let Pairs : Finset (ℤ × ℤ) :=
    (yActiveUSet B e ℓ m' x z).biUnion (fun u => (Fib_t u).image (fun t => (t, u)))
  have hF1_map : ∀ t u : ℤ, F1Int x (yCoordMap x v ℓ m' (t, u)) = ((ℓ * m' : ℕ) : ℤ) * u := by
    intro t u
    unfold yCoordMap F1Int; dsimp
    calc x.1 * ((ℓ : ℤ) * (t * x.2 + (m' : ℤ) * u * v.2)) -
            x.2 * ((ℓ : ℤ) * (t * x.1 + (m' : ℤ) * u * v.1))
        = (ℓ : ℤ) * (m' : ℤ) * u * (x.1 * v.2 - x.2 * v.1) := by ring
      _ = ((ℓ * m' : ℕ) : ℤ) * u := by
          have : x.1 * v.2 - x.2 * v.1 = 1 := hdet
          rw [this]; push_cast; ring
  have hFv_map : ∀ t u : ℤ, F1Int (yCoordMap x v ℓ m' (t, u)) v = (ℓ : ℤ) * t := by
    intro t u
    unfold yCoordMap F1Int; dsimp
    calc (ℓ : ℤ) * (t * x.1 + (m' : ℤ) * u * v.1) * v.2 -
            (ℓ : ℤ) * (t * x.2 + (m' : ℤ) * u * v.2) * v.1
        = (ℓ : ℤ) * t * (x.1 * v.2 - x.2 * v.1) := by ring
      _ = (ℓ : ℤ) * t := by
          have : x.1 * v.2 - x.2 * v.1 = 1 := hdet
          rw [this]; ring
  have hinj_map : Function.Injective (yCoordMap x v ℓ m') := by
    rintro ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ h
    have hu_eq : ((ℓ * m' : ℕ) : ℤ) * u₁ = ((ℓ * m' : ℕ) : ℤ) * u₂ := by
      rw [← hF1_map t₁ u₁, ← hF1_map t₂ u₂, h]
    have ht_eq : (ℓ : ℤ) * t₁ = (ℓ : ℤ) * t₂ := by
      rw [← hFv_map t₁ u₁, ← hFv_map t₂ u₂, h]
    have hℓm'_ne : ((ℓ * m' : ℕ) : ℤ) ≠ 0 := by positivity
    have hℓ_ne : (ℓ : ℤ) ≠ 0 := by positivity
    exact Prod.ext (mul_left_cancel₀ hℓ_ne ht_eq) (mul_left_cancel₀ hℓm'_ne hu_eq)
  have hcast_coord : ∀ t u : ℤ,
      (((yCoordMap x v ℓ m' (t, u)).1 : ℝ), ((yCoordMap x v ℓ m' (t, u)).2 : ℝ)) =
        yShearLin x v ℓ m' ((t : ℝ), (u : ℝ)) := by
    intro t u
    unfold yCoordMap yShearLin
    rw [shearLin_apply]
    ext <;> dsimp <;> push_cast <;> ring
  have hnat_to_real_mem : ∀ y : ℤ × ℤ,
      (K_diag B * MaxNorm2 x < MaxNorm2 y ∧
        K_w B * e < (F1Int x y).natAbs ∧
        chartHeightNumer x y z ≤ e * Nat.floor B) ↔
      ((y.1 : ℝ), (y.2 : ℝ)) ∈ shavedYSet B (Nat.floor B : ℝ) e x z := by
    intro y
    have hnorm_eq : (MaxNorm2 y : ℝ) = realNorm2 ((y.1 : ℝ), (y.2 : ℝ)) := by
      unfold MaxNorm2 realNorm2; push_cast; simp
    have hf1_eq : ((F1Int x y).natAbs : ℝ) = |F1Real x ((y.1 : ℝ), (y.2 : ℝ))| := by
      have : ((F1Int x y : ℤ) : ℝ) = F1Real x ((y.1 : ℝ), (y.2 : ℝ)) := by
        unfold F1Int F1Real; push_cast; rfl
      rw [← this]; simp
    have hf2_eq : ((F2Int x y z).natAbs : ℝ) = |F2Real x z ((y.1 : ℝ), (y.2 : ℝ))| := by
      have : ((F2Int x y z : ℤ) : ℝ) = F2Real x z ((y.1 : ℝ), (y.2 : ℝ)) := by
        unfold F2Int F2Real; push_cast; rfl
      rw [← this]; simp
    have hnum_eq : (chartHeightNumer x y z : ℝ) =
        (MaxNorm2 x : ℝ) * realNorm2 ((y.1 : ℝ), (y.2 : ℝ)) * (MaxNorm2 z : ℝ) *
          max (|F1Real x ((y.1 : ℝ), (y.2 : ℝ))| * (MaxNorm2 z : ℝ))
            |F2Real x z ((y.1 : ℝ), (y.2 : ℝ))| := by
      unfold chartHeightNumer
      push_cast
      rw [hnorm_eq, hf1_eq, hf2_eq]
    unfold shavedYSet paramYSet
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1r : ((K_diag B * MaxNorm2 x : ℕ) : ℝ) < (MaxNorm2 y : ℝ) := by exact_mod_cast h1
      have h2r : ((K_w B * e : ℕ) : ℝ) < ((F1Int x y).natAbs : ℝ) := by exact_mod_cast h2
      have h3r : (chartHeightNumer x y z : ℝ) ≤ ((e * Nat.floor B : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at h1r h2r h3r
      rw [hnorm_eq] at h1r
      rw [hf1_eq] at h2r
      rw [hnum_eq] at h3r
      exact ⟨h1r, h2r, h3r⟩
    · rintro ⟨h1r, h2r, h3r⟩
      rw [← hnorm_eq] at h1r
      rw [← hf1_eq] at h2r
      rw [← hnum_eq] at h3r
      have h1' : ((K_diag B * MaxNorm2 x : ℕ) : ℝ) < (MaxNorm2 y : ℝ) := by push_cast; exact h1r
      have h2' : ((K_w B * e : ℕ) : ℝ) < ((F1Int x y).natAbs : ℝ) := by push_cast; exact h2r
      have h3' : (chartHeightNumer x y z : ℝ) ≤ ((e * Nat.floor B : ℕ) : ℝ) := by push_cast; exact h3r
      exact ⟨by exact_mod_cast h1', by exact_mod_cast h2', by exact_mod_cast h3'⟩
  have himg_eq : shavedYDivFinset B e m ℓ x z = Pairs.image (yCoordMap x v ℓ m') := by
    ext y
    simp only [Pairs, Fib_t, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · intro hy
      obtain ⟨hysub, hℓ1, hℓ2⟩ := Finset.mem_filter.mp hy
      obtain ⟨hy_box, hY_gt, hF1_gt, hnum_le, hm_dvd⟩ := Finset.mem_filter.mp hysub
      obtain ⟨y'₁, hy'₁⟩ := hℓ1
      obtain ⟨y'₂, hy'₂⟩ := hℓ2
      let y' : ℤ × ℤ := (y'₁, y'₂)
      have hy_eq : y = ((ℓ : ℤ) * y'.1, (ℓ : ℤ) * y'.2) := Prod.ext hy'₁ hy'₂
      have hf1_y : F1Int x y = (ℓ : ℤ) * F1Int x y' := by
        rw [hy_eq]; unfold F1Int; dsimp; ring
      have hm'_dvd : (m' : ℤ) ∣ F1Int x y' := by
        have hdvd1 : ((g * m' : ℕ) : ℤ) ∣ ((g * ℓ' : ℕ) : ℤ) * F1Int x y' := by
          rwa [hgm', hgℓ', ← hf1_y]
        have hdvd_nat : (g * m') ∣ (g * ℓ') * (F1Int x y').natAbs := by
          have := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdvd1)
          simpa [Int.natAbs_mul] using this
        rw [mul_assoc] at hdvd_nat
        have hm'_l : m' ∣ ℓ' * (F1Int x y').natAbs :=
          (Nat.mul_dvd_mul_iff_left hg1).mp hdvd_nat
        exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (hcop_m'ℓ'.dvd_of_dvd_mul_left hm'_l))
      obtain ⟨u, hu_eq⟩ := hm'_dvd
      let t : ℤ := F1Int y' v
      have hcoord_eq : yCoordMap x v ℓ m' (t, u) = y := by
        rw [hy_eq]
        dsimp [t, y', yCoordMap, F1Int] at hu_eq hdet ⊢
        have hx1_id : (y'₁ * v.2 - y'₂ * v.1) * x.1 + (m' : ℤ) * u * v.1 = y'₁ := by
          rw [← hu_eq]
          calc (y'₁ * v.2 - y'₂ * v.1) * x.1 + (x.1 * y'₂ - x.2 * y'₁) * v.1
              = y'₁ * (x.1 * v.2 - x.2 * v.1) := by ring
            _ = y'₁ := by rw [hdet]; ring
        have hx2_id : (y'₁ * v.2 - y'₂ * v.1) * x.2 + (m' : ℤ) * u * v.2 = y'₂ := by
          rw [← hu_eq]
          calc (y'₁ * v.2 - y'₂ * v.1) * x.2 + (x.1 * y'₂ - x.2 * y'₁) * v.2
              = y'₂ * (x.1 * v.2 - x.2 * v.1) := by ring
            _ = y'₂ := by rw [hdet]; ring
        rw [hx1_id, hx2_id]
      have hreal_mem : yShearLin x v ℓ m' ((t : ℝ), (u : ℝ)) ∈
          shavedYSet B (Nat.floor B : ℝ) e x z := by
        rw [← hcast_coord, hcoord_eq]
        exact (hnat_to_real_mem y).mp ⟨hY_gt, hF1_gt, hnum_le⟩
      obtain ⟨hu_r, ht_slice⟩ := (yShearLin_mem_paramYSet_iff e ℓ m' hx_cop hx1 hz1
        (t : ℝ) (u : ℝ)).mp hreal_mem
      have hu_gt : K_w B * e < ℓ * m' * u.natAbs := by
        have habs_u : |(u : ℝ)| = (u.natAbs : ℝ) := by simp
        rw [habs_u] at hu_r
        have hr' : ((K_w B * e : ℕ) : ℝ) < ((ℓ * m' * u.natAbs : ℕ) : ℝ) := by
          push_cast; exact hu_r
        exact_mod_cast hr'
      have hu_le : u.natAbs ≤
          (e * Nat.floor B) / (K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2) := by
        have hf1_abs : (F1Int x y).natAbs = ℓ * m' * u.natAbs := by
          rw [← hcoord_eq, hF1_map, Int.natAbs_mul, Int.natAbs_natCast]
        have hmul_le : u.natAbs * (K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2) ≤
            e * Nat.floor B := by
          calc u.natAbs * (K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2)
              = MaxNorm2 x * (K_diag B * MaxNorm2 x) * MaxNorm2 z *
                  ((ℓ * m' * u.natAbs) * MaxNorm2 z) := by ring
            _ ≤ MaxNorm2 x * MaxNorm2 y * MaxNorm2 z *
                  ((F1Int x y).natAbs * MaxNorm2 z) := by
                rw [← hf1_abs]
                exact Nat.mul_le_mul
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hY_gt.le))
                  (Nat.mul_le_mul_right _ le_rfl)
            _ ≤ chartHeightNumer x y z := Nat.mul_le_mul_left _ (le_max_left _ _)
            _ ≤ e * Nat.floor B := hnum_le
        have hden_pos : 0 < K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2 := by
          have := K_diag_ge_one_local hB
          positivity
        exact (Nat.le_div_iff_mul_le hden_pos).mpr hmul_le
      have hu_act : u ∈ yActiveUSet B e ℓ m' x z := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hu_gt⟩
        have hz_le : (u.natAbs : ℤ) ≤
            (((e * Nat.floor B) / (K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2) : ℕ) : ℤ) :=
          by exact_mod_cast hu_le
        have habs := abs_le.mp (by simpa using hz_le : |u| ≤ _)
        exact habs
      have ht_box : (t : ℝ) ∈ Set.Icc (-(T_box : ℝ)) (T_box : ℝ) := by
        have := yTauSlice_subset_Icc hB hℓ hx_cop hx1 hz1 hu_r ht_slice
        simpa [T_box] using this
      have ht_icc : t ∈ Finset.Icc (-(T_box : ℤ)) (T_box : ℤ) := by
        obtain ⟨h1, h2⟩ := ht_box
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      exact ⟨(t, u), ⟨u, hu_act, t, Finset.mem_filter.mpr ⟨ht_icc, ht_slice⟩, rfl⟩, hcoord_eq⟩
    · rintro ⟨⟨t, u⟩, ⟨u', hu_act, t', ht_fib, htu⟩, rfl⟩
      rcases Prod.mk.inj htu with ⟨ht_eq, hu_eq⟩
      subst t'; subst u'
      obtain ⟨_, hu_gt⟩ := Finset.mem_filter.mp hu_act
      obtain ⟨_, ht_slice⟩ := Finset.mem_filter.mp ht_fib
      have hu_r : (K_w B : ℝ) * (e : ℝ) < (ℓ : ℝ) * (m' : ℝ) * |(u : ℝ)| := by
        have hr' : ((K_w B * e : ℕ) : ℝ) < ((ℓ * m' * u.natAbs : ℕ) : ℝ) := by exact_mod_cast hu_gt
        have habs_u : |(u : ℝ)| = (u.natAbs : ℝ) := by simp
        rw [habs_u]; push_cast at hr'; exact hr'
      have hreal_mem : yShearLin x v ℓ m' ((t : ℝ), (u : ℝ)) ∈
          shavedYSet B (Nat.floor B : ℝ) e x z :=
        (yShearLin_mem_paramYSet_iff e ℓ m' hx_cop hx1 hz1 (t : ℝ) (u : ℝ)).mpr ⟨hu_r, ht_slice⟩
      rw [← hcast_coord] at hreal_mem
      obtain ⟨hY_gt, hF1_gt, hnum_le⟩ := (hnat_to_real_mem _).mpr hreal_mem
      set y := yCoordMap x v ℓ m' (t, u)
      have hKw1 : 1 ≤ K_w B := K_w_ge_one_local hB
      have hf1_ge_e : e ≤ (F1Int x y).natAbs :=
        (le_mul_of_one_le_left (Nat.zero_le e) hKw1).trans hF1_gt.le
      have hf1_pos : 1 ≤ (F1Int x y).natAbs := le_trans he hf1_ge_e
      have hy_le : MaxNorm2 y ≤ Nat.floor B := by
        have hmul : MaxNorm2 y * (F1Int x y).natAbs ≤ Nat.floor B * (F1Int x y).natAbs := by
          calc MaxNorm2 y * (F1Int x y).natAbs
              = 1 * MaxNorm2 y * 1 * ((F1Int x y).natAbs * 1) := by ring
            _ ≤ MaxNorm2 x * MaxNorm2 y * MaxNorm2 z * ((F1Int x y).natAbs * MaxNorm2 z) :=
                Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul_right _ hx1) hz1)
                  (Nat.mul_le_mul_left _ hz1)
            _ ≤ chartHeightNumer x y z := Nat.mul_le_mul_left _ (le_max_left _ _)
            _ ≤ e * Nat.floor B := hnum_le
            _ ≤ (F1Int x y).natAbs * Nat.floor B := Nat.mul_le_mul_right _ hf1_ge_e
            _ = Nat.floor B * (F1Int x y).natAbs := by ring
        exact Nat.le_of_mul_le_mul_right hmul hf1_pos
      have hm_dvd : (m : ℤ) ∣ F1Int x y := by
        rw [hF1_map t u]
        have hm_lm : m ∣ ℓ * m' := by
          rw [← hgm', ← hgℓ']
          exact ⟨ℓ', by ring⟩
        exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hm_lm) u
      have hℓ1 : (ℓ : ℤ) ∣ y.1 := ⟨t * x.1 + (m' : ℤ) * u * v.1, rfl⟩
      have hℓ2 : (ℓ : ℤ) ∣ y.2 := ⟨t * x.2 + (m' : ℤ) * u * v.2, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hy_le, hY_gt, hF1_gt, hnum_le, hm_dvd⟩,
         hℓ1, hℓ2⟩
  rw [himg_eq, Finset.card_image_of_injective Pairs hinj_map]
  dsimp [Pairs]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ =>
      Finset.card_image_of_injective _ fun t₁ t₂ h => (Prod.mk.inj h).1
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp h2
    exact hne (Prod.mk.inj heq).2.symm

private lemma shavedYDivFinset_eq_empty_of_gt_floor {B : ℝ} (hB : Real.exp 32 ≤ B)
    (e m : ℕ) {ℓ : ℕ} (hℓ : Nat.floor B < ℓ) {x z : ℤ × ℤ} (hx1 : 1 ≤ MaxNorm2 x) :
    shavedYDivFinset B e m ℓ x z = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨hysub, h1, h2⟩ := Finset.mem_filter.mp hy
  obtain ⟨hbox, hY_gt, _, _, _⟩ := Finset.mem_filter.mp hysub
  have hY_hi : MaxNorm2 y ≤ Nat.floor B := mem_intBox2_iff.mp hbox
  have hKd1 : 1 ≤ K_diag B := K_diag_ge_one_local hB
  have h0 : 0 < K_diag B * MaxNorm2 x := Nat.mul_pos hKd1 hx1
  have hY1 : 1 ≤ MaxNorm2 y := by omega
  rcases max_choice y.1.natAbs y.2.natAbs with hm1 | hm2
  · have hy1_pos : 1 ≤ y.1.natAbs := by unfold MaxNorm2 at hY1; omega
    have hd1 : ℓ ∣ y.1.natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h1)
    have hle : ℓ ≤ y.1.natAbs := Nat.le_of_dvd hy1_pos hd1
    have hhi : y.1.natAbs ≤ Nat.floor B := by unfold MaxNorm2 at hY_hi; omega
    omega
  · have hy2_pos : 1 ≤ y.2.natAbs := by unfold MaxNorm2 at hY1; omega
    have hd2 : ℓ ∣ y.2.natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h2)
    have hle : ℓ ≤ y.2.natAbs := Nat.le_of_dvd hy2_pos hd2
    have hhi : y.2.natAbs ≤ Nat.floor B := by unfold MaxNorm2 at hY_hi; omega
    omega

private lemma half_pow_le_floor_pow {B : ℝ} (hB : Real.exp 32 ≤ B) {d : ℕ} (hd : 1 ≤ d) :
    (1 / 2 : ℝ) * (Real.log B) ^ d ≤ ((Nat.floor ((Real.log B) ^ d) : ℕ) : ℝ) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hpow_ge2 : (2 : ℝ) ≤ (Real.log B) ^ d := by
    calc (2 : ℝ) ≤ (Real.log B) ^ 1 := by rw [pow_one]; linarith
      _ ≤ (Real.log B) ^ d := pow_le_pow_right₀ (by linarith) hd
  have hsub := Nat.sub_one_lt_floor ((Real.log B) ^ d)
  linarith

private lemma abs_shavedYDivFinset_sub_sum_yTauSlice_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {e m ℓ : ℕ} (he : 1 ≤ e) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {x z : ℤ × ℤ} (hx_cop : Int.gcd x.1 x.2 = 1) (hx1 : 1 ≤ MaxNorm2 x) (hz1 : 1 ≤ MaxNorm2 z) :
    let m' := m / Nat.gcd m ℓ
    |((shavedYDivFinset B e m ℓ x z).card : ℝ) -
        ∑ u ∈ yActiveUSet B e ℓ m' x z,
          MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))| ≤
      (128 * (e : ℝ) * B * (Nat.gcd m ℓ : ℝ)) /
        ((Real.log B) ^ 60 * (ℓ : ℝ) * (m : ℝ) *
          (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  set g := Nat.gcd m ℓ
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left ℓ hm
  set m' := m / g
  have hgm' : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m ℓ)
  have hm'1 : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m ℓ)) hg1
  let T_box := 2 * Nat.floor B * MaxNorm2 x
  have hcard_eq := card_shavedYDivFinset_eq_sum_intTau hB he hm hℓ hx_cop hx1 hz1
  dsimp only at hcard_eq
  have hpt : ∀ u ∈ yActiveUSet B e ℓ m' x z,
      |(((Finset.Icc (-(T_box : ℤ)) (T_box : ℤ)).filter
          (fun t : ℤ => (t : ℝ) ∈ yTauSlice B e ℓ m' x z (u : ℝ))).card : ℝ) -
        MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))| ≤ 32 := by
    intro u hu
    obtain ⟨_, hu_gt⟩ := Finset.mem_filter.mp hu
    have hu_r : (K_w B : ℝ) * (e : ℝ) < (ℓ : ℝ) * (m' : ℝ) * |(u : ℝ)| := by
      have hr' : ((K_w B * e : ℕ) : ℝ) < ((ℓ * m' * u.natAbs : ℕ) : ℝ) := by exact_mod_cast hu_gt
      have habs_u : |(u : ℝ)| = (u.natAbs : ℝ) := by simp
      rw [habs_u]; push_cast at hr'; exact hr'
    have hsub := yTauSlice_subset_Icc hB hℓ hx_cop hx1 hz1 hu_r
    unfold yTauSlice at hsub ⊢
    exact abs_int_card_sub_volume_tauSlice_le _ _ _ _ _ _ _ _ _ _ hsub
  have hsum_err :
      |((shavedYDivFinset B e m ℓ x z).card : ℝ) -
        ∑ u ∈ yActiveUSet B e ℓ m' x z,
          MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))| ≤
      32 * ((yActiveUSet B e ℓ m' x z).card : ℝ) := by
    rw [hcard_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc |(∑ u ∈ yActiveUSet B e ℓ m' x z,
            ((((Finset.Icc (-(T_box : ℤ)) (T_box : ℤ)).filter
                (fun t : ℤ => (t : ℝ) ∈ yTauSlice B e ℓ m' x z (u : ℝ))).card : ℝ) -
              MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))))|
        ≤ ∑ u ∈ yActiveUSet B e ℓ m' x z,
            |(((Finset.Icc (-(T_box : ℤ)) (T_box : ℤ)).filter
                (fun t : ℤ => (t : ℝ) ∈ yTauSlice B e ℓ m' x z (u : ℝ))).card : ℝ) -
              MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ yActiveUSet B e ℓ m' x z, (32 : ℝ) := Finset.sum_le_sum hpt
      _ = 32 * ((yActiveUSet B e ℓ m' x z).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  let D_nat := K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2
  let U_hi := (e * Nat.floor B) / D_nat
  have hKd_half : (1 / 2 : ℝ) * (Real.log B) ^ 60 ≤ (K_diag B : ℝ) :=
    half_pow_le_floor_pow hB (by norm_num : 1 ≤ 60)
  have hKd_pos : (0 : ℝ) < (K_diag B : ℝ) := lt_of_lt_of_le (by positivity) hKd_half
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hX_pos : (0 : ℝ) < (MaxNorm2 x : ℝ) := by exact_mod_cast hx1
  have hZ_pos : (0 : ℝ) < (MaxNorm2 z : ℝ) := by exact_mod_cast hz1
  have hgm'_r : (g : ℝ) * (m' : ℝ) = (m : ℝ) := by exact_mod_cast hgm'
  have hU_le : (U_hi : ℝ) ≤
      ((e : ℝ) * B) /
        ((K_diag B : ℝ) * (ℓ : ℝ) * (m' : ℝ) * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : U_hi * D_nat ≤ e * Nat.floor B := Nat.div_mul_le_self _ _
    have hr : ((U_hi * D_nat : ℕ) : ℝ) ≤ ((e * Nat.floor B : ℕ) : ℝ) := by exact_mod_cast hnat
    have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
    dsimp [D_nat] at hr
    push_cast at hr
    exact hr.trans (mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg e))
  have hcard_r : ((yActiveUSet B e ℓ m' x z).card : ℝ) ≤ 2 * (U_hi : ℝ) := by
    have := card_yActiveUSet_le (B := B) e ℓ m' x z
    exact_mod_cast this
  calc |((shavedYDivFinset B e m ℓ x z).card : ℝ) -
          ∑ u ∈ yActiveUSet B e ℓ m' x z,
            MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))|
      ≤ 32 * (2 * (U_hi : ℝ)) :=
        hsum_err.trans (mul_le_mul_of_nonneg_left hcard_r (by norm_num))
    _ ≤ 64 * (((e : ℝ) * B) /
          ((K_diag B : ℝ) * (ℓ : ℝ) * (m' : ℝ) *
            (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) := by
        linarith
    _ ≤ 64 * (((e : ℝ) * B) /
          (((1 / 2 : ℝ) * (Real.log B) ^ 60) * (ℓ : ℝ) * (m' : ℝ) *
            (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hKd_half (by positivity))
              (by positivity))
            (by positivity))
          (by positivity)
    _ = (128 * (e : ℝ) * B * (g : ℝ)) /
          ((Real.log B) ^ 60 * (ℓ : ℝ) * ((g : ℝ) * (m' : ℝ)) *
            (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
        field_simp [hg_pos.ne', hm'_pos.ne', hℓ_pos.ne', hX_pos.ne', hZ_pos.ne',
          (by positivity : (Real.log B) ^ 60 ≠ 0)]
        ring
    _ = (128 * (e : ℝ) * B * (g : ℝ)) /
          ((Real.log B) ^ 60 * (ℓ : ℝ) * (m : ℝ) *
            (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
        rw [hgm'_r]

private lemma sum_inv_abs_yActiveUSet_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {e ℓ m' : ℕ} (he_hi : e ≤ Nat.floor B)
    (x z : ℤ × ℤ) :
    (∑ u ∈ yActiveUSet B e ℓ m' x z, (1 : ℝ) / |(u : ℝ)|) ≤ 14 * Real.log B := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  let U_hi := (e * Nat.floor B) / (K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2)
  rcases eq_zero_or_pos U_hi with hU0 | hU_pos
  · have hemp : yActiveUSet B e ℓ m' x z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨hIcc, hgt⟩ := Finset.mem_filter.mp hu
      have h0 : -(0 : ℤ) ≤ u ∧ u ≤ (0 : ℤ) := by
        simpa [U_hi, hU0] using Finset.mem_Icc.mp hIcc
      have hu0 : u = 0 := by omega
      subst hu0; simp at hgt
    rw [hemp, Finset.sum_empty]; positivity
  · have hU_le : U_hi ≤ Nat.floor B * Nat.floor B :=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ he_hi)
    have hlog_le : ((Nat.log 2 U_hi + 1 : ℕ) : ℝ) ≤ 7 * Real.log B := by
      refine nat_log2_add_one_le_seven_log hB ?_
      have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
      calc (U_hi : ℝ) ≤ ((Nat.floor B * Nat.floor B : ℕ) : ℝ) := by exact_mod_cast hU_le
        _ = (Nat.floor B : ℝ) * (Nat.floor B : ℝ) := by push_cast; ring
        _ ≤ B * B := mul_le_mul hfl hfl (Nat.cast_nonneg _) hB_pos.le
        _ ≤ 7 * B ^ 2 := by nlinarith
    let PosSet : Finset ℤ := (Finset.Icc 1 U_hi).image (fun q : ℕ => (q : ℤ))
    let NegSet : Finset ℤ := (Finset.Icc 1 U_hi).image (fun q : ℕ => -(q : ℤ))
    have hsub : yActiveUSet B e ℓ m' x z ⊆ PosSet ∪ NegSet := by
      intro u hu
      obtain ⟨hIcc, hgt⟩ := Finset.mem_filter.mp hu
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIcc
      have hu_ne : u ≠ 0 := by rintro rfl; simp at hgt
      rw [Finset.mem_union]
      rcases lt_or_gt_of_ne hu_ne with hneg | hpos
      · right
        refine Finset.mem_image.mpr ⟨u.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
      · left
        refine Finset.mem_image.mpr ⟨u.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
    have hpos_sum : (∑ u ∈ PosSet, (1 : ℝ) / |(u : ℝ)|) ≤ 7 * Real.log B := by
      dsimp [PosSet]
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
      have heq : (∑ q ∈ Finset.Icc 1 U_hi, (1 : ℝ) / |((q : ℤ) : ℝ)|) =
          ∑ q ∈ Finset.Icc 1 U_hi, (1 : ℝ) / (q : ℝ) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
      rw [heq]
      exact (sum_inv_Icc_le_local hU_pos).trans hlog_le
    have hneg_sum : (∑ u ∈ NegSet, (1 : ℝ) / |(u : ℝ)|) ≤ 7 * Real.log B := by
      dsimp [NegSet]
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective (neg_inj.mp h))]
      refine (le_of_eq ?_).trans ((sum_inv_Icc_le_local hU_pos).trans hlog_le)
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
    have hdisj_pn : Disjoint PosSet NegSet := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨q₂, hq₂, heq⟩ := Finset.mem_image.mp h2
      have h1' : 1 ≤ q₁ := (Finset.mem_Icc.mp hq₁).1
      have h2' : 1 ≤ q₂ := (Finset.mem_Icc.mp hq₂).1
      omega
    calc (∑ u ∈ yActiveUSet B e ℓ m' x z, (1 : ℝ) / |(u : ℝ)|)
        ≤ ∑ u ∈ PosSet ∪ NegSet, (1 : ℝ) / |(u : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ u ∈ PosSet, (1 : ℝ) / |(u : ℝ)|) + (∑ u ∈ NegSet, (1 : ℝ) / |(u : ℝ)|) :=
          Finset.sum_union hdisj_pn
      _ ≤ 7 * Real.log B + 7 * Real.log B := add_le_add hpos_sum hneg_sum
      _ = 14 * Real.log B := by ring

private lemma card_shavedYDivFinset_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {e m ℓ : ℕ} (he : 1 ≤ e) (he_hi : e ≤ Nat.floor B) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {x z : ℤ × ℤ} (hx_cop : Int.gcd x.1 x.2 = 1) (hx1 : 1 ≤ MaxNorm2 x) (hz1 : 1 ≤ MaxNorm2 z) :
    ((shavedYDivFinset B e m ℓ x z).card : ℝ) ≤
      (28 * (e : ℝ) * B * Real.log B * (Nat.gcd m ℓ : ℝ)) /
        ((ℓ : ℝ) ^ 2 * (m : ℝ) * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) +
      (128 * (e : ℝ) * B * (Nat.gcd m ℓ : ℝ)) /
        ((Real.log B) ^ 60 * (ℓ : ℝ) * (m : ℝ) *
          (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  set g := Nat.gcd m ℓ
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left ℓ hm
  set m' := m / g
  have hgm' : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m ℓ)
  have hm'1 : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m ℓ)) hg1
  have herr := abs_shavedYDivFinset_sub_sum_yTauSlice_le hB he hm hℓ hx_cop hx1 hz1
  dsimp only at herr
  have hvol_sum :
      (∑ u ∈ yActiveUSet B e ℓ m' x z,
        MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))) ≤
      (28 * (e : ℝ) * B * Real.log B * (g : ℝ)) /
        ((ℓ : ℝ) ^ 2 * (m : ℝ) * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
    have hpt : ∀ u ∈ yActiveUSet B e ℓ m' x z,
        MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ)) ≤
          ((2 * (e : ℝ) * B) /
            ((ℓ : ℝ) ^ 2 * (m' : ℝ) * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) *
          ((1 : ℝ) / |(u : ℝ)|) := by
      intro u hu
      obtain ⟨_, hu_gt⟩ := Finset.mem_filter.mp hu
      have hu_ne : u ≠ 0 := by rintro rfl; simp at hu_gt
      have hu_abs : 0 < |(u : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hu_ne)
      have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
      calc MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))
          ≤ (2 * (e : ℝ) * (Nat.floor B : ℝ)) /
              ((ℓ : ℝ) ^ 2 * (m' : ℝ) * |(u : ℝ)| *
                (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) :=
            volume_real_yTauSlice_le hℓ hm'1 hx1 hz1 hu_abs
        _ ≤ (2 * (e : ℝ) * B) /
              ((ℓ : ℝ) ^ 2 * (m' : ℝ) * |(u : ℝ)| *
                (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hfl (by positivity)
        _ = ((2 * (e : ℝ) * B) /
              ((ℓ : ℝ) ^ 2 * (m' : ℝ) * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) *
            ((1 : ℝ) / |(u : ℝ)|) := by ring
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    have hX_pos : (0 : ℝ) < (MaxNorm2 x : ℝ) := by exact_mod_cast hx1
    have hZ_pos : (0 : ℝ) < (MaxNorm2 z : ℝ) := by exact_mod_cast hz1
    have hgm'_r : (g : ℝ) * (m' : ℝ) = (m : ℝ) := by exact_mod_cast hgm'
    calc (∑ u ∈ yActiveUSet B e ℓ m' x z,
            MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ)))
        ≤ ∑ u ∈ yActiveUSet B e ℓ m' x z,
            (((2 * (e : ℝ) * B) /
              ((ℓ : ℝ) ^ 2 * (m' : ℝ) * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) *
            ((1 : ℝ) / |(u : ℝ)|)) := Finset.sum_le_sum hpt
      _ = ((2 * (e : ℝ) * B) /
            ((ℓ : ℝ) ^ 2 * (m' : ℝ) * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) *
          (∑ u ∈ yActiveUSet B e ℓ m' x z, (1 : ℝ) / |(u : ℝ)|) := by
          rw [← Finset.mul_sum]
      _ ≤ ((2 * (e : ℝ) * B) /
            ((ℓ : ℝ) ^ 2 * (m' : ℝ) * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) *
          (14 * Real.log B) :=
          mul_le_mul_of_nonneg_left (sum_inv_abs_yActiveUSet_le hB he_hi x z) (by positivity)
      _ = (28 * (e : ℝ) * B * Real.log B * (g : ℝ)) /
            ((ℓ : ℝ) ^ 2 * ((g : ℝ) * (m' : ℝ)) *
              (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
          field_simp [hg_pos.ne', hm'_pos.ne', hℓ_pos.ne', hX_pos.ne', hZ_pos.ne']
          ring
      _ = (28 * (e : ℝ) * B * Real.log B * (g : ℝ)) /
            ((ℓ : ℝ) ^ 2 * (m : ℝ) *
              (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
          rw [hgm'_r]
  have h1 := (abs_le.mp herr).2
  linarith

private lemma sum_gcd_div_sq_Icc_le {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    (∑ ℓ ∈ Finset.Icc 1 M, (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) ≤
      3 * (m.divisors.card : ℝ) := by
  have htau1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
    have : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
  rcases eq_zero_or_pos M with rfl | hM
  · simp
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Ioc 1 M) := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : (Nat.gcd m 1 : ℝ) / (((1 : ℕ) : ℝ) ^ 2) = 1 := by simp
    rw [h1]
    have h2 := sum_gcd_div_sq_Ioc_le (M := M) hm le_rfl
    have h2' : (∑ ℓ ∈ Finset.Ioc 1 M, (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) ≤
        2 * (m.divisors.card : ℝ) := by
      simpa using h2
    linarith

private lemma abs_moebius_cast_le_one (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]


/-! ### Subsection 3.3c: `δ_τ`-Translated `w`-Step Sandwiching & Packing Bound for `1 ≤ ℓ ≤ L_y B` -/

private lemma continuous_shearLin (p₁ p₂ q₁ q₂ : ℝ) :
    Continuous (shearLin p₁ p₂ q₁ q₂) := by
  have heq : (shearLin p₁ p₂ q₁ q₂ : ℝ × ℝ → ℝ × ℝ) =
      fun p => (p₁ * p.1 + q₁ * p.2, p₂ * p.1 + q₂ * p.2) :=
    funext fun ⟨τ, w⟩ => shearLin_apply p₁ p₂ q₁ q₂ τ w
  rw [heq]
  fun_prop

private lemma abs_realNorm2_sub_le (a b : ℝ × ℝ) :
    |realNorm2 a - realNorm2 b| ≤ realNorm2 (a - b) := by
  have haux : ∀ p q : ℝ × ℝ, realNorm2 p ≤ realNorm2 (p - q) + realNorm2 q := by
    intro p q
    unfold realNorm2
    refine max_le ?_ ?_
    · calc |p.1| = |(p.1 - q.1) + q.1| := by ring_nf
        _ ≤ |p.1 - q.1| + |q.1| := abs_add_le _ _
        _ ≤ max |(p - q).1| |(p - q).2| + max |q.1| |q.2| :=
            add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc |p.2| = |(p.2 - q.2) + q.2| := by ring_nf
        _ ≤ |p.2 - q.2| + |q.2| := abs_add_le _ _
        _ ≤ max |(p - q).1| |(p - q).2| + max |q.1| |q.2| :=
            add_le_add (le_max_right _ _) (le_max_right _ _)
  have hsym : realNorm2 (b - a) = realNorm2 (a - b) := by
    unfold realNorm2
    change max |b.1 - a.1| |b.2 - a.2| = max |a.1 - b.1| |a.2 - b.2|
    rw [abs_sub_comm b.1 a.1, abs_sub_comm b.2 a.2]
  rw [abs_le]
  have h1 := haux a b
  have h2 := haux b a
  rw [hsym] at h2
  exact ⟨by linarith, by linarith⟩

private lemma abs_F1Real_le_two_mul_realNorm2 (x : ℤ × ℤ) (η : ℝ × ℝ) :
    |F1Real x η| ≤ 2 * (MaxNorm2 x : ℝ) * realNorm2 η := by
  have hx1 : |(x.1 : ℝ)| ≤ (MaxNorm2 x : ℝ) := by
    have : (x.1.natAbs : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast (le_max_left _ _)
    simpa using this
  have hx2 : |(x.2 : ℝ)| ≤ (MaxNorm2 x : ℝ) := by
    have : (x.2.natAbs : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast (le_max_right _ _)
    simpa using this
  unfold F1Real
  calc |(x.1 : ℝ) * η.2 - (x.2 : ℝ) * η.1|
      ≤ |(x.1 : ℝ) * η.2| + |(x.2 : ℝ) * η.1| := abs_sub _ _
    _ = |(x.1 : ℝ)| * |η.2| + |(x.2 : ℝ)| * |η.1| := by rw [abs_mul, abs_mul]
    _ ≤ (MaxNorm2 x : ℝ) * realNorm2 η + (MaxNorm2 x : ℝ) * realNorm2 η :=
        add_le_add
          (mul_le_mul hx1 (le_max_right _ _) (abs_nonneg _) (Nat.cast_nonneg _))
          (mul_le_mul hx2 (le_max_left _ _) (abs_nonneg _) (Nat.cast_nonneg _))
    _ = 2 * (MaxNorm2 x : ℝ) * realNorm2 η := by ring

private lemma exists_yShear_tau_shift (ℓ m' : ℕ) {x : ℤ × ℤ} (z : ℤ × ℤ)
    (hx_cop : Int.gcd x.1 x.2 = 1) (hx1 : 1 ≤ MaxNorm2 x) :
    let v := bezoutPartner x
    let Δ := ((ℓ : ℝ) * (m' : ℝ)) / 2
    ∃ c_sh : ℝ, ∀ (τ u₁ u₂ : ℝ), |u₂ - u₁| ≤ 1 / 2 →
      let η₁ := yShearLin x v ℓ m' (τ, u₁)
      let η₂ := yShearLin x v ℓ m' (τ + c_sh * (u₂ - u₁), u₂)
      realNorm2 (η₂ - η₁) ≤ Δ / (MaxNorm2 x : ℝ) ∧
      |F1Real x η₂ - F1Real x η₁| ≤ Δ ∧
      |F2Real x z η₂ - F2Real x z η₁| ≤ Δ * (MaxNorm2 z : ℝ) := by
  set v := bezoutPartner x
  set Δ := ((ℓ : ℝ) * (m' : ℝ)) / 2
  have hdet : F1Int x v = 1 := F1Int_bezoutPartner hx_cop
  have hdet_r : (x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ) = 1 := by
    have : ((F1Int x v : ℤ) : ℝ) = 1 := by rw [hdet]; norm_num
    unfold F1Int at this; push_cast at this; exact this
  have hX_pos : (0 : ℝ) < (MaxNorm2 x : ℝ) := by exact_mod_cast hx1
  have hx1_le : |(x.1 : ℝ)| ≤ (MaxNorm2 x : ℝ) := by
    have : (x.1.natAbs : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast (le_max_left _ _)
    simpa using this
  have hx2_le : |(x.2 : ℝ)| ≤ (MaxNorm2 x : ℝ) := by
    have : (x.2.natAbs : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast (le_max_right _ _)
    simpa using this
  have hz1_le : |(z.1 : ℝ)| ≤ (MaxNorm2 z : ℝ) := by
    have : (z.1.natAbs : ℝ) ≤ (MaxNorm2 z : ℝ) := by exact_mod_cast (le_max_left _ _)
    simpa using this
  have hz2_le : |(z.2 : ℝ)| ≤ (MaxNorm2 z : ℝ) := by
    have : (z.2.natAbs : ℝ) ≤ (MaxNorm2 z : ℝ) := by exact_mod_cast (le_max_right _ _)
    simpa using this
  have hF1_sub : ∀ a b : ℝ × ℝ, F1Real x a - F1Real x b = F1Real x (a - b) := fun a b => by
    unfold F1Real; change _ = (x.1 : ℝ) * (a.2 - b.2) - (x.2 : ℝ) * (a.1 - b.1); ring
  have hF2_sub : ∀ a b : ℝ × ℝ, F2Real x z a - F2Real x z b = F2Real x z (a - b) := fun a b => by
    unfold F2Real
    change _ = (x.1 : ℝ) * (a.1 - b.1) * (z.2 : ℝ) - (x.2 : ℝ) * (a.2 - b.2) * (z.1 : ℝ)
    ring
  rcases max_choice x.1.natAbs x.2.natAbs with hdom1 | hdom2
  · have hx1_abs : |(x.1 : ℝ)| = (MaxNorm2 x : ℝ) := by
      unfold MaxNorm2; rw [hdom1]; simp
    have hx1_ne : (x.1 : ℝ) ≠ 0 := abs_ne_zero.mp (by rw [hx1_abs]; exact hX_pos.ne')
    refine ⟨-((m' : ℝ) * (v.1 : ℝ) / (x.1 : ℝ)), fun τ u₁ u₂ hdu => ?_⟩
    set δu := u₂ - u₁
    set c_sh := -((m' : ℝ) * (v.1 : ℝ) / (x.1 : ℝ))
    set η₁ := yShearLin x v ℓ m' (τ, u₁)
    set η₂ := yShearLin x v ℓ m' (τ + c_sh * δu, u₂)
    have hdiff : η₂ - η₁ = (0, ((ℓ : ℝ) * (m' : ℝ) * δu) / (x.1 : ℝ)) := by
      dsimp [η₁, η₂, yShearLin]
      rw [shearLin_apply, shearLin_apply]
      ext
      · dsimp [c_sh, δu]; field_simp [hx1_ne]; ring
      · dsimp [c_sh, δu]
        rw [eq_div_iff hx1_ne]
        have hid : (((ℓ : ℝ) * (x.2 : ℝ) * (τ + -((m' : ℝ) * (v.1 : ℝ) / (x.1 : ℝ)) * (u₂ - u₁)) +
            (ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u₂) -
            ((ℓ : ℝ) * (x.2 : ℝ) * τ + (ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * u₁)) * (x.1 : ℝ) =
            (ℓ : ℝ) * (m' : ℝ) * (u₂ - u₁) *
              ((x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ)) := by
          field_simp [hx1_ne]; ring
        rw [hid, hdet_r, mul_one]
    have hprod_le : |(ℓ : ℝ) * (m' : ℝ) * δu| ≤ Δ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ℓ),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m')]
      calc (ℓ : ℝ) * (m' : ℝ) * |δu|
          ≤ (ℓ : ℝ) * (m' : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hdu (by positivity)
        _ = Δ := by dsimp [Δ]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hdiff]; unfold realNorm2; dsimp
      rw [abs_zero, max_eq_right (abs_nonneg _), abs_div, hx1_abs]
      exact div_le_div_of_nonneg_right hprod_le hX_pos.le
    · rw [hF1_sub, hdiff]; unfold F1Real; dsimp
      have heq : (x.1 : ℝ) * ((ℓ : ℝ) * (m' : ℝ) * δu / (x.1 : ℝ)) - (x.2 : ℝ) * 0 =
          (ℓ : ℝ) * (m' : ℝ) * δu := by field_simp [hx1_ne]; ring
      rw [heq]; exact hprod_le
    · rw [hF2_sub, hdiff]; unfold F2Real; dsimp
      have heq : (x.1 : ℝ) * 0 * (z.2 : ℝ) -
          (x.2 : ℝ) * ((ℓ : ℝ) * (m' : ℝ) * δu / (x.1 : ℝ)) * (z.1 : ℝ) =
          -((x.2 : ℝ) * ((ℓ : ℝ) * (m' : ℝ) * δu / (x.1 : ℝ)) * (z.1 : ℝ)) := by ring
      rw [heq, abs_neg, abs_mul, abs_mul, abs_div, hx1_abs]
      have h1 : |(x.2 : ℝ)| * (|(ℓ : ℝ) * (m' : ℝ) * δu| / (MaxNorm2 x : ℝ)) ≤ Δ := by
        calc |(x.2 : ℝ)| * (|(ℓ : ℝ) * (m' : ℝ) * δu| / (MaxNorm2 x : ℝ))
            ≤ (MaxNorm2 x : ℝ) * (Δ / (MaxNorm2 x : ℝ)) :=
              mul_le_mul hx2_le (div_le_div_of_nonneg_right hprod_le hX_pos.le)
                (by positivity) hX_pos.le
          _ = Δ := mul_div_cancel₀ _ hX_pos.ne'
      exact mul_le_mul h1 hz1_le (abs_nonneg _) (by dsimp [Δ]; positivity)
  · have hx2_abs : |(x.2 : ℝ)| = (MaxNorm2 x : ℝ) := by
      unfold MaxNorm2; rw [hdom2]; simp
    have hx2_ne : (x.2 : ℝ) ≠ 0 := abs_ne_zero.mp (by rw [hx2_abs]; exact hX_pos.ne')
    refine ⟨-((m' : ℝ) * (v.2 : ℝ) / (x.2 : ℝ)), fun τ u₁ u₂ hdu => ?_⟩
    set δu := u₂ - u₁
    set c_sh := -((m' : ℝ) * (v.2 : ℝ) / (x.2 : ℝ))
    set η₁ := yShearLin x v ℓ m' (τ, u₁)
    set η₂ := yShearLin x v ℓ m' (τ + c_sh * δu, u₂)
    have hdiff : η₂ - η₁ = (-(((ℓ : ℝ) * (m' : ℝ) * δu) / (x.2 : ℝ)), 0) := by
      dsimp [η₁, η₂, yShearLin]
      rw [shearLin_apply, shearLin_apply]
      ext
      · dsimp [c_sh, δu]
        conv_rhs => rw [← neg_div]
        rw [eq_div_iff hx2_ne]
        have hid : (((ℓ : ℝ) * (x.1 : ℝ) * (τ + -((m' : ℝ) * (v.2 : ℝ) / (x.2 : ℝ)) * (u₂ - u₁)) +
            (ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u₂) -
            ((ℓ : ℝ) * (x.1 : ℝ) * τ + (ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * u₁)) * (x.2 : ℝ) =
            -((ℓ : ℝ) * (m' : ℝ) * (u₂ - u₁) *
              ((x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ))) := by
          field_simp [hx2_ne]; ring
        rw [hid, hdet_r, mul_one]
      · dsimp [c_sh, δu]; field_simp [hx2_ne]; ring
    have hprod_le : |(ℓ : ℝ) * (m' : ℝ) * δu| ≤ Δ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ℓ),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m')]
      calc (ℓ : ℝ) * (m' : ℝ) * |δu|
          ≤ (ℓ : ℝ) * (m' : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hdu (by positivity)
        _ = Δ := by dsimp [Δ]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hdiff]; unfold realNorm2; dsimp
      rw [abs_neg, abs_zero, max_eq_left (abs_nonneg _), abs_div, hx2_abs]
      exact div_le_div_of_nonneg_right hprod_le hX_pos.le
    · rw [hF1_sub, hdiff]; unfold F1Real; dsimp
      have heq : (x.1 : ℝ) * 0 - (x.2 : ℝ) * -((ℓ : ℝ) * (m' : ℝ) * δu / (x.2 : ℝ)) =
          (ℓ : ℝ) * (m' : ℝ) * δu := by field_simp [hx2_ne]; ring
      rw [heq]; exact hprod_le
    · rw [hF2_sub, hdiff]; unfold F2Real; dsimp
      have heq : (x.1 : ℝ) * -((ℓ : ℝ) * (m' : ℝ) * δu / (x.2 : ℝ)) * (z.2 : ℝ) -
          (x.2 : ℝ) * 0 * (z.1 : ℝ) =
          -((x.1 : ℝ) * ((ℓ : ℝ) * (m' : ℝ) * δu / (x.2 : ℝ)) * (z.2 : ℝ)) := by ring
      rw [heq, abs_neg, abs_mul, abs_mul, abs_div, hx2_abs]
      have h1 : |(x.1 : ℝ)| * (|(ℓ : ℝ) * (m' : ℝ) * δu| / (MaxNorm2 x : ℝ)) ≤ Δ := by
        calc |(x.1 : ℝ)| * (|(ℓ : ℝ) * (m' : ℝ) * δu| / (MaxNorm2 x : ℝ))
            ≤ (MaxNorm2 x : ℝ) * (Δ / (MaxNorm2 x : ℝ)) :=
              mul_le_mul hx1_le (div_le_div_of_nonneg_right hprod_le hX_pos.le)
                (by positivity) hX_pos.le
          _ = Δ := mul_div_cancel₀ _ hX_pos.ne'
      exact mul_le_mul h1 hz2_le (abs_nonneg _) (by dsimp [Δ]; positivity)

private lemma yShear_shift_paramYSet_mem {R_y R_f H Δ ε : ℝ} {e : ℕ} {x z : ℤ × ℤ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {η₁ η₂ : ℝ × ℝ}
    (hΔ_f1 : Δ ≤ ε * |F1Real x η₁|)
    (hΔ_norm : Δ / (MaxNorm2 x : ℝ) ≤ ε * realNorm2 η₁)
    (hnorm_diff : realNorm2 (η₂ - η₁) ≤ Δ / (MaxNorm2 x : ℝ))
    (hf1_diff : |F1Real x η₂ - F1Real x η₁| ≤ Δ)
    (hf2_diff : |F2Real x z η₂ - F2Real x z η₁| ≤ Δ * (MaxNorm2 z : ℝ))
    (hmem : η₁ ∈ paramYSet R_y R_f H e x z) :
    η₂ ∈ paramYSet ((1 - ε) * R_y) ((1 - ε) * R_f) ((1 + ε) ^ 2 * H) e x z := by
  obtain ⟨h1, h2, h3⟩ := hmem
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hnorm_ab : |realNorm2 η₂ - realNorm2 η₁| ≤ ε * realNorm2 η₁ :=
    (abs_realNorm2_sub_le η₂ η₁).trans (hnorm_diff.trans hΔ_norm)
  have hf1_ab : |(|F1Real x η₂| - |F1Real x η₁|)| ≤ ε * |F1Real x η₁| :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (hf1_diff.trans hΔ_f1)
  have hf2_ab : |(|F2Real x z η₂| - |F2Real x z η₁|)| ≤ Δ * (MaxNorm2 z : ℝ) :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans hf2_diff
  have hnorm_lo : (1 - ε) * realNorm2 η₁ ≤ realNorm2 η₂ := by
    linarith [(abs_le.mp hnorm_ab).1]
  have hnorm_hi : realNorm2 η₂ ≤ (1 + ε) * realNorm2 η₁ := by
    linarith [(abs_le.mp hnorm_ab).2]
  have hf1_lo : (1 - ε) * |F1Real x η₁| ≤ |F1Real x η₂| := by
    linarith [(abs_le.mp hf1_ab).1]
  have hf1_hi : |F1Real x η₂| ≤ (1 + ε) * |F1Real x η₁| := by
    linarith [(abs_le.mp hf1_ab).2]
  let Z := (MaxNorm2 z : ℝ)
  have hZ_nn : 0 ≤ Z := Nat.cast_nonneg _
  let M₁ := max (|F1Real x η₁| * Z) |F2Real x z η₁|
  let M₂ := max (|F1Real x η₂| * Z) |F2Real x z η₂|
  have hM1_nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (le_max_right _ _)
  have hM2_nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (le_max_right _ _)
  have hM_hi : M₂ ≤ (1 + ε) * M₁ := by
    refine max_le ?_ ?_
    · calc |F1Real x η₂| * Z ≤ ((1 + ε) * |F1Real x η₁|) * Z :=
          mul_le_mul_of_nonneg_right hf1_hi hZ_nn
        _ = (1 + ε) * (|F1Real x η₁| * Z) := by ring
        _ ≤ (1 + ε) * M₁ := mul_le_mul_of_nonneg_left (le_max_left _ _) h1pε_pos.le
    · have h2a : |F2Real x z η₂| ≤ |F2Real x z η₁| + Δ * Z := by
        linarith [(abs_le.mp hf2_ab).2]
      have h2b : Δ * Z ≤ ε * M₁ := by
        calc Δ * Z ≤ (ε * |F1Real x η₁|) * Z := mul_le_mul_of_nonneg_right hΔ_f1 hZ_nn
          _ = ε * (|F1Real x η₁| * Z) := by ring
          _ ≤ ε * M₁ := mul_le_mul_of_nonneg_left (le_max_left _ _) hε_pos.le
      calc |F2Real x z η₂| ≤ M₁ + ε * M₁ := (h2a.trans (add_le_add (le_max_right _ _) h2b))
        _ = (1 + ε) * M₁ := by ring
  have hnorm1_nn : 0 ≤ realNorm2 η₁ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hnorm2_nn : 0 ≤ realNorm2 η₂ := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨lt_of_lt_of_le (mul_lt_mul_of_pos_left h1 h1mε_pos) hnorm_lo,
    lt_of_lt_of_le (mul_lt_mul_of_pos_left h2 h1mε_pos) hf1_lo, ?_⟩
  calc (MaxNorm2 x : ℝ) * realNorm2 η₂ * Z * M₂
      ≤ (MaxNorm2 x : ℝ) * ((1 + ε) * realNorm2 η₁) * Z * ((1 + ε) * M₁) := by
        refine mul_le_mul ?_ hM_hi hM2_nn (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnorm_hi (Nat.cast_nonneg _)) hZ_nn
    _ = (1 + ε) ^ 2 * ((MaxNorm2 x : ℝ) * realNorm2 η₁ * Z * M₁) := by ring
    _ ≤ (1 + ε) ^ 2 * ((e : ℝ) * H) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = (e : ℝ) * ((1 + ε) ^ 2 * H) := by ring

private lemma abs_sum_yTauSlice_sub_shavedYArea_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {e k ℓ : ℕ} (he : 1 ≤ e) (hk : 1 ≤ k) (hk_hi : k ≤ K_mob B)
    (hℓ : 1 ≤ ℓ) (hℓ_hi : ℓ ≤ L_y B)
    {x z : ℤ × ℤ} (hx_cop : Int.gcd x.1 x.2 = 1) (hx1 : 1 ≤ MaxNorm2 x) (hz1 : 1 ≤ MaxNorm2 z) :
    let m := e * k
    let m' := m / Nat.gcd m ℓ
    |(∑ u ∈ yActiveUSet B e ℓ m' x z,
        MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))) -
      (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B (Nat.floor B : ℝ) e x z| ≤
    (8192 * (e : ℝ) * B) /
      ((Real.log B) ^ 21 * (ℓ : ℝ) ^ 2 * (m' : ℝ) *
        (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hB_ge1 : (1 : ℝ) ≤ B := (by norm_num : (1 : ℝ) ≤ 32 + 1).trans
    ((Real.add_one_le_exp 32).trans hB)
  let L := Real.log B
  have hL : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < L := by linarith
  set m := e * k
  have hm : 1 ≤ m := Nat.mul_pos he hk
  set g := Nat.gcd m ℓ
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left ℓ hm
  set m' := m / g
  have hm'1 : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m ℓ)) hg1
  set v := bezoutPartner x
  let X := (MaxNorm2 x : ℝ)
  let Z := (MaxNorm2 z : ℝ)
  have hX_pos : 0 < X := by dsimp [X]; exact_mod_cast hx1
  have hZ_pos : 0 < Z := by dsimp [Z]; exact_mod_cast hz1
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
  let B_fl : ℝ := (Nat.floor B : ℝ)
  have hBfl_pos : 0 < B_fl := by
    have : 1 ≤ Nat.floor B := Nat.floor_pos.mpr hB_ge1
    dsimp [B_fl]; exact_mod_cast this
  have hBfl_le : B_fl ≤ B := Nat.floor_le hB_pos.le
  let ε : ℝ := 4 / L ^ 24
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 16 := by
    dsimp [ε]
    have hL24 : (64 : ℝ) ≤ L ^ 24 := by
      calc (64 : ℝ) ≤ (32 : ℝ) ^ 2 := by norm_num
        _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
        _ ≤ L ^ 24 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hL24).trans (by norm_num)
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  let Δ : ℝ := ((ℓ : ℝ) * (m' : ℝ)) / 2
  have hΔ_le : Δ ≤ (1 / 2 : ℝ) * L ^ 36 * (e : ℝ) := by
    have hℓ_L : (ℓ : ℝ) ≤ L ^ 16 := by
      have h1 : (ℓ : ℝ) ≤ (L_y B : ℝ) := by exact_mod_cast hℓ_hi
      exact h1.trans (Nat.floor_le (by positivity))
    have hm'_L : (m' : ℝ) ≤ (e : ℝ) * L ^ 20 := by
      have h1 : m' ≤ e * K_mob B := (Nat.div_le_self m g).trans (Nat.mul_le_mul_left e hk_hi)
      have h2 : (m' : ℝ) ≤ (e : ℝ) * (K_mob B : ℝ) := by
        have hr : (m' : ℝ) ≤ ((e * K_mob B : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at hr; exact hr
      exact h2.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) he_pos.le)
    calc Δ = ((ℓ : ℝ) * (m' : ℝ)) / 2 := rfl
      _ ≤ (L ^ 16 * ((e : ℝ) * L ^ 20)) / 2 := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul hℓ_L hm'_L (Nat.cast_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * L ^ 36 * (e : ℝ) := by ring
  let R_y0 : ℝ := (K_diag B : ℝ) * X
  let R_f0 : ℝ := (K_w B : ℝ) * (e : ℝ)
  have hRy0_nn : 0 ≤ R_y0 := by dsimp [R_y0]; positivity
  have hKw_half : (1 / 2 : ℝ) * L ^ 60 ≤ (K_w B : ℝ) :=
    half_pow_le_floor_pow hB (by norm_num : 1 ≤ 60)
  have hRf0_ge : (1 / 2 : ℝ) * L ^ 60 * (e : ℝ) ≤ R_f0 := by
    dsimp [R_f0]; exact mul_le_mul_of_nonneg_right hKw_half he_pos.le
  have hRf0_pos : 0 < R_f0 := lt_of_lt_of_le (by positivity) hRf0_ge
  have hrel_bounds : ∀ η₁ : ℝ × ℝ, R_f0 ≤ |F1Real x η₁| →
      Δ ≤ ε * |F1Real x η₁| ∧ Δ / X ≤ ε * realNorm2 η₁ := by
    intro η₁ hf1_ge
    have hf1_L : (1 / 2 : ℝ) * L ^ 60 * (e : ℝ) ≤ |F1Real x η₁| := hRf0_ge.trans hf1_ge
    have hb1 : Δ ≤ ε * |F1Real x η₁| := by
      calc Δ ≤ (1 / 2 : ℝ) * L ^ 36 * (e : ℝ) := hΔ_le
        _ = (1 / L ^ 24) * ((1 / 2 : ℝ) * L ^ 60 * (e : ℝ)) := by
            field_simp [hL_pos.ne']
        _ ≤ ε * |F1Real x η₁| := by
            refine mul_le_mul ?_ hf1_L (by positivity) hε_pos.le
            dsimp [ε]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hnorm_L : ((1 / 4 : ℝ) * L ^ 60 * (e : ℝ)) / X ≤ realNorm2 η₁ := by
      have h2 := abs_F1Real_le_two_mul_realNorm2 x η₁
      rw [div_le_iff₀ hX_pos]
      have : (1 / 2 : ℝ) * L ^ 60 * (e : ℝ) ≤ 2 * X * realNorm2 η₁ := hf1_L.trans h2
      linarith
    have hb2 : Δ / X ≤ ε * realNorm2 η₁ := by
      calc Δ / X ≤ ((1 / 2 : ℝ) * L ^ 36 * (e : ℝ)) / X :=
            div_le_div_of_nonneg_right hΔ_le hX_pos.le
        _ = (2 / L ^ 24) * (((1 / 4 : ℝ) * L ^ 60 * (e : ℝ)) / X) := by
            field_simp [hL_pos.ne', hX_pos.ne']; ring
        _ ≤ ε * realNorm2 η₁ := by
            refine mul_le_mul ?_ hnorm_L (by positivity) hε_pos.le
            dsimp [ε]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact ⟨hb1, hb2⟩
  obtain ⟨c_sh, hc_sh⟩ := exists_yShear_tau_shift ℓ m' z hx_cop hx1
  dsimp only at hc_sh
  have hdet_y : 0 <
      ((ℓ : ℝ) * (x.1 : ℝ)) * ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ)) -
        ((ℓ : ℝ) * (x.2 : ℝ)) * ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ)) := by
    have hdet : F1Int x v = 1 := F1Int_bezoutPartner hx_cop
    have hdet_r : (x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ) = 1 := by
      have : ((F1Int x v : ℤ) : ℝ) = 1 := by rw [hdet]; norm_num
      unfold F1Int at this; push_cast at this; exact this
    have heq : ((ℓ : ℝ) * (x.1 : ℝ)) * ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ)) -
        ((ℓ : ℝ) * (x.2 : ℝ)) * ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ)) =
        (ℓ : ℝ) ^ 2 * (m' : ℝ) := by
      calc ((ℓ : ℝ) * (x.1 : ℝ)) * ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ)) -
              ((ℓ : ℝ) * (x.2 : ℝ)) * ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ))
          = (ℓ : ℝ) ^ 2 * (m' : ℝ) * ((x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ)) := by ring
        _ = (ℓ : ℝ) ^ 2 * (m' : ℝ) := by rw [hdet_r]; ring
    rw [heq]; positivity
  have hdet_y_eq :
      ((ℓ : ℝ) * (x.1 : ℝ)) * ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ)) -
        ((ℓ : ℝ) * (x.2 : ℝ)) * ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ)) =
      (ℓ : ℝ) ^ 2 * (m' : ℝ) := by
    have hdet : F1Int x v = 1 := F1Int_bezoutPartner hx_cop
    have hdet_r : (x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ) = 1 := by
      have : ((F1Int x v : ℤ) : ℝ) = 1 := by rw [hdet]; norm_num
      unfold F1Int at this; push_cast at this; exact this
    calc ((ℓ : ℝ) * (x.1 : ℝ)) * ((ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ)) -
            ((ℓ : ℝ) * (x.2 : ℝ)) * ((ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ))
        = (ℓ : ℝ) ^ 2 * (m' : ℝ) * ((x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ)) := by ring
      _ = (ℓ : ℝ) ^ 2 * (m' : ℝ) := by rw [hdet_r]; ring
  let U_hi := (e * Nat.floor B) / (K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2)
  let c_fn (u : ℤ) : ENNReal :=
    if K_w B * e < ℓ * m' * u.natAbs then volume (yTauSlice B e ℓ m' x z (u : ℝ)) else 0
  have hc_sum_eq :
      (∑ u ∈ Finset.Icc (-(U_hi : ℤ)) (U_hi : ℤ), (c_fn u).toReal) =
        ∑ u ∈ yActiveUSet B e ℓ m' x z,
          MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ)) := by
    have hrew :
        (∑ u ∈ Finset.Icc (-(U_hi : ℤ)) (U_hi : ℤ), (c_fn u).toReal) =
          ∑ u ∈ Finset.Icc (-(U_hi : ℤ)) (U_hi : ℤ),
            if K_w B * e < ℓ * m' * u.natAbs then
              MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))
            else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [c_fn]
      by_cases h : K_w B * e < ℓ * m' * u.natAbs
      · simp only [h, ↓reduceIte]; rfl
      · simp only [h, ↓reduceIte, ENNReal.toReal_zero]
    rw [hrew, ← Finset.sum_filter]
    rfl
  let H_plus : ℝ := ((1 + ε) / (1 - ε)) ^ 2 * B_fl
  let H_minus : ℝ := ((1 - ε) / (1 + ε)) ^ 2 * B_fl
  let S_plus := paramYSet ((1 - ε) * R_y0) ((1 - ε) * R_f0) ((1 + ε) ^ 2 * B_fl) e x z
  let P_plus := (yShearLin x v ℓ m') ⁻¹' S_plus
  have hPplus_meas : MeasurableSet P_plus :=
    (measurableSet_paramYSet _ _ _ e x z).preimage (continuous_shearLin _ _ _ _).measurable
  have hPplus_fin : volume P_plus ≠ ⊤ := by
    dsimp [P_plus, yShearLin]
    rw [volume_preimage_shearLin hdet_y.ne']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (volume_paramYSet_ne_top (mul_nonneg h1mε_pos.le hRy0_nn)
        (mul_pos h1mε_pos hRf0_pos) _ e hx1 hz1)
  have hupper_step :
      (∑ u ∈ yActiveUSet B e ℓ m' x z,
        MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))) ≤
      (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B H_plus e x z := by
    rw [← hc_sum_eq]
    have hstep := sum_slice_le_volume_real_of_step (U := U_hi) hPplus_meas hPplus_fin c_fn ?_
    · have hvol_P : MeasureTheory.volume.real P_plus =
          (((1 - ε) ^ 2) / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B H_plus e x z := by
        dsimp [P_plus, yShearLin]
        rw [volume_real_preimage_shearLin hdet_y, hdet_y_eq]
        have hS_eq : S_plus =
            paramYSet ((1 - ε) * R_y0) ((1 - ε) * R_f0) ((1 - ε) ^ 2 * H_plus) e x z := by
          dsimp [S_plus, H_plus]
          congr 1
          field_simp [h1mε_pos.ne']
        rw [hS_eq, volume_real_paramYSet_homog h1mε_pos]
        unfold shavedYArea shavedYSet
        dsimp [R_y0, R_f0]
        ring
      rw [hvol_P] at hstep
      have h1m_le1 : (1 - ε) ^ 2 ≤ 1 := by
        calc (1 - ε) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h1mε_pos.le (by linarith) 2
          _ = 1 := one_pow 2
      refine hstep.trans (mul_le_mul_of_nonneg_right ?_ MeasureTheory.measureReal_nonneg)
      exact div_le_div_of_nonneg_right h1m_le1 (by positivity)
    · rintro u _ w ⟨hw1, hw2⟩
      dsimp [c_fn]
      by_cases hu_gt : K_w B * e < ℓ * m' * u.natAbs
      · simp only [hu_gt, ↓reduceIte]
        have hu_r : R_f0 < (ℓ : ℝ) * (m' : ℝ) * |(u : ℝ)| := by
          have hr' : ((K_w B * e : ℕ) : ℝ) < ((ℓ * m' * u.natAbs : ℕ) : ℝ) := by exact_mod_cast hu_gt
          have habs_u : |(u : ℝ)| = (u.natAbs : ℝ) := by simp
          dsimp [R_f0]; rw [habs_u]; push_cast at hr'; exact hr'
        have hdw : |w - (u : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← volume_preimage_add_right_R (yTauSlice B e ℓ m' x z (u : ℝ)) (-(c_sh * (w - (u : ℝ))))]
        refine measure_mono fun τ' hτ' => ?_
        set τ := τ' + -(c_sh * (w - (u : ℝ)))
        have hτ'_eq : τ' = τ + c_sh * (w - (u : ℝ)) := by dsimp [τ]; ring
        have hmem1 : yShearLin x v ℓ m' (τ, (u : ℝ)) ∈ paramYSet R_y0 R_f0 B_fl e x z :=
          (yShearLin_mem_paramYSet_iff e ℓ m' hx_cop hx1 hz1 τ (u : ℝ)).mpr ⟨hu_r, hτ'⟩
        obtain ⟨hb1, hb2⟩ := hrel_bounds _ hmem1.2.1.le
        obtain ⟨hd1, hd2, hd3⟩ := hc_sh τ (u : ℝ) w hdw
        change yShearLin x v ℓ m' (τ', w) ∈ S_plus
        rw [hτ'_eq]
        exact yShear_shift_paramYSet_mem hε_pos (by linarith) hb1 hb2 hd1 hd2 hd3 hmem1
      · simp only [hu_gt, ↓reduceIte]; exact zero_le
  let r_m : ℝ := 1 / (1 - ε)
  have hrm_gt1 : 1 < r_m := by dsimp [r_m]; rw [one_lt_div h1mε_pos]; linarith
  have hrm_pos : 0 < r_m := lt_trans zero_lt_one hrm_gt1
  let S_minus := paramYSet (r_m * R_y0) (r_m * R_f0) ((1 / (1 + ε) ^ 2) * B_fl) e x z
  let P_minus := (yShearLin x v ℓ m') ⁻¹' S_minus
  have hPminus_meas : MeasurableSet P_minus :=
    (measurableSet_paramYSet _ _ _ e x z).preimage (continuous_shearLin _ _ _ _).measurable
  have hPminus_shift : ∀ (τ w : ℝ) (u : ℤ),
      (τ, w) ∈ P_minus → |(u : ℝ) - w| ≤ 1 / 2 →
        K_w B * e < ℓ * m' * u.natAbs ∧
        u.natAbs ≤ U_hi ∧
        τ + c_sh * ((u : ℝ) - w) ∈ yTauSlice B e ℓ m' x z (u : ℝ) := by
    intro τ w u hmem_p hdu
    have hmem1 : yShearLin x v ℓ m' (τ, w) ∈ S_minus := hmem_p
    have hf1_ge : R_f0 ≤ |F1Real x (yShearLin x v ℓ m' (τ, w))| :=
      (le_mul_of_one_le_left hRf0_pos.le hrm_gt1.le).trans hmem1.2.1.le
    obtain ⟨hb1, hb2⟩ := hrel_bounds _ hf1_ge
    obtain ⟨hd1, hd2, hd3⟩ := hc_sh τ w (u : ℝ) hdu
    have hmem2 := yShear_shift_paramYSet_mem hε_pos (by linarith) hb1 hb2 hd1 hd2 hd3 hmem1
    have hS2_eq :
        paramYSet ((1 - ε) * (r_m * R_y0)) ((1 - ε) * (r_m * R_f0))
          ((1 + ε) ^ 2 * ((1 / (1 + ε) ^ 2) * B_fl)) e x z =
        paramYSet R_y0 R_f0 B_fl e x z := by
      congr 1
      · dsimp [r_m]; field_simp [h1mε_pos.ne']
      · dsimp [r_m]; field_simp [h1mε_pos.ne']
      · field_simp [h1pε_pos.ne']
    rw [hS2_eq] at hmem2
    obtain ⟨hu_r, hτ_sl⟩ :=
      (yShearLin_mem_paramYSet_iff e ℓ m' hx_cop hx1 hz1
        (τ + c_sh * ((u : ℝ) - w)) (u : ℝ)).mp hmem2
    have hu_gt : K_w B * e < ℓ * m' * u.natAbs := by
      have habs_u : |(u : ℝ)| = (u.natAbs : ℝ) := by simp
      dsimp [R_f0] at hu_r
      rw [habs_u] at hu_r
      have hr' : ((K_w B * e : ℕ) : ℝ) < ((ℓ * m' * u.natAbs : ℕ) : ℝ) := by
        push_cast; exact hu_r
      exact_mod_cast hr'
    have hu_le : u.natAbs ≤ U_hi := by
      obtain ⟨hY_r, _, hH_r⟩ := hmem2
      set η₂ := yShearLin x v ℓ m' (τ + c_sh * ((u : ℝ) - w), (u : ℝ))
      have hnorm_η₂_nn : 0 ≤ realNorm2 η₂ := le_trans (abs_nonneg _) (le_max_left _ _)
      have hf1_η₂ : |F1Real x η₂| = (ℓ : ℝ) * (m' : ℝ) * (u.natAbs : ℝ) := by
        have hdet : F1Int x v = 1 := F1Int_bezoutPartner hx_cop
        have hdet_r : (x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ) = 1 := by
          have : ((F1Int x v : ℤ) : ℝ) = 1 := by rw [hdet]; norm_num
          unfold F1Int at this; push_cast at this; exact this
        have h1 : F1Real x η₂ = (ℓ : ℝ) * (m' : ℝ) * (u : ℝ) := by
          dsimp [η₂, yShearLin]; rw [shearLin_apply]; unfold F1Real; dsimp
          calc (x.1 : ℝ) * ((ℓ : ℝ) * (x.2 : ℝ) * (τ + c_sh * ((u : ℝ) - w)) +
                  (ℓ : ℝ) * (m' : ℝ) * (v.2 : ℝ) * (u : ℝ)) -
                (x.2 : ℝ) * ((ℓ : ℝ) * (x.1 : ℝ) * (τ + c_sh * ((u : ℝ) - w)) +
                  (ℓ : ℝ) * (m' : ℝ) * (v.1 : ℝ) * (u : ℝ))
              = (ℓ : ℝ) * (m' : ℝ) * (u : ℝ) *
                  ((x.1 : ℝ) * (v.2 : ℝ) - (x.2 : ℝ) * (v.1 : ℝ)) := by ring
            _ = (ℓ : ℝ) * (m' : ℝ) * (u : ℝ) := by rw [hdet_r]; ring
        rw [h1, abs_mul, abs_mul, abs_of_pos hℓ_pos, abs_of_pos hm'_pos]; simp
      have hmul_r :
          ((u.natAbs * (K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2) : ℕ) : ℝ) ≤
            ((e * Nat.floor B : ℕ) : ℝ) := by
        push_cast
        calc (u.natAbs : ℝ) * ((K_diag B : ℝ) * (ℓ : ℝ) * (m' : ℝ) *
                (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)
            = X * R_y0 * Z * (((ℓ : ℝ) * (m' : ℝ) * (u.natAbs : ℝ)) * Z) := by
              dsimp [X, Z, R_y0]; ring
          _ ≤ X * realNorm2 η₂ * Z * (|F1Real x η₂| * Z) := by
              rw [← hf1_η₂]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hY_r.le hX_pos.le) hZ_pos.le
          _ ≤ X * realNorm2 η₂ * Z * max (|F1Real x η₂| * Z) |F2Real x z η₂| :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
          _ ≤ (e : ℝ) * B_fl := hH_r
      have hmul_n :
          u.natAbs * (K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2) ≤
            e * Nat.floor B := by exact_mod_cast hmul_r
      have hden_pos : 0 < K_diag B * ℓ * m' * (MaxNorm2 x) ^ 2 * (MaxNorm2 z) ^ 2 := by
        have := K_diag_ge_one_local hB
        positivity
      exact (Nat.le_div_iff_mul_le hden_pos).mpr hmul_n
    exact ⟨hu_gt, hu_le, hτ_sl⟩
  have hlower_step :
      (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B H_minus e x z ≤
      ∑ u ∈ yActiveUSet B e ℓ m' x z,
        MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ)) := by
    rw [← hc_sum_eq]
    have hc_fin : ∀ u ∈ Finset.Icc (-(U_hi : ℤ)) (U_hi : ℤ), c_fn u ≠ ⊤ := by
      intro u _
      dsimp [c_fn]
      by_cases h : K_w B * e < ℓ * m' * u.natAbs
      · simp only [h, ↓reduceIte]
        have hu_r : (K_w B : ℝ) * (e : ℝ) < (ℓ : ℝ) * (m' : ℝ) * |(u : ℝ)| := by
          have hr' : ((K_w B * e : ℕ) : ℝ) < ((ℓ * m' * u.natAbs : ℕ) : ℝ) := by exact_mod_cast h
          have habs_u : |(u : ℝ)| = (u.natAbs : ℝ) := by simp
          rw [habs_u]; push_cast at hr'; exact hr'
        have hbox_fin : volume
            (Set.Icc (-((2 * Nat.floor B * MaxNorm2 x : ℕ) : ℝ))
              ((2 * Nat.floor B * MaxNorm2 x : ℕ) : ℝ)) ≠ ⊤ := by
          rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top hbox_fin
          (measure_mono (yTauSlice_subset_Icc hB hℓ hx_cop hx1 hz1 hu_r))
      · simp only [h, ↓reduceIte]; exact ENNReal.zero_ne_top
    have hS_w : ∀ p ∈ P_minus, p.2 ∈ Set.Ioc (-(U_hi : ℝ) - 1 / 2) ((U_hi : ℝ) + 1 / 2) := by
      rintro ⟨τ, w⟩ hp
      let u : ℤ := Int.ceil (w - 1 / 2)
      have hu1 : (u : ℝ) - 1 / 2 < w := by
        have := Int.ceil_lt_add_one (w - 1 / 2); linarith
      have hu2 : w ≤ (u : ℝ) + 1 / 2 := by
        have := Int.le_ceil (w - 1 / 2); linarith
      have hdu : |(u : ℝ) - w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨_, hu_le, _⟩ := hPminus_shift τ w u hp hdu
      have habs_u : |(u : ℝ)| ≤ (U_hi : ℝ) := by
        have hr : (u.natAbs : ℝ) ≤ (U_hi : ℝ) := by exact_mod_cast hu_le
        simpa using hr
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs_u
      exact ⟨by linarith, by linarith⟩
    have hstep := volume_real_le_sum_slice_of_step (U := U_hi) hPminus_meas hS_w c_fn hc_fin ?_
    · have hvol_P : MeasureTheory.volume.real P_minus =
          ((r_m ^ 2) / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B H_minus e x z := by
        dsimp [P_minus, yShearLin]
        rw [volume_real_preimage_shearLin hdet_y, hdet_y_eq]
        have hS_eq : S_minus =
            paramYSet (r_m * R_y0) (r_m * R_f0) (r_m ^ 2 * H_minus) e x z := by
          dsimp [S_minus, H_minus, r_m]
          congr 1
          field_simp [h1mε_pos.ne', h1pε_pos.ne']
        rw [hS_eq, volume_real_paramYSet_homog hrm_pos]
        unfold shavedYArea shavedYSet
        dsimp [R_y0, R_f0]
        ring
      rw [hvol_P] at hstep
      have h1_le_rm2 : (1 : ℝ) ≤ r_m ^ 2 := one_le_pow₀ hrm_gt1.le
      refine (mul_le_mul_of_nonneg_right ?_ MeasureTheory.measureReal_nonneg).trans hstep
      exact div_le_div_of_nonneg_right h1_le_rm2 (by positivity)
    · rintro u _ w ⟨hw1, hw2⟩
      have hdu : |(u : ℝ) - w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      dsimp [c_fn]
      by_cases hu_gt : K_w B * e < ℓ * m' * u.natAbs
      · simp only [hu_gt, ↓reduceIte]
        rw [← volume_preimage_add_right_R (yTauSlice B e ℓ m' x z (u : ℝ)) (c_sh * ((u : ℝ) - w))]
        exact measure_mono fun τ hτ => (hPminus_shift τ w u hτ hdu).2.2
      · simp only [hu_gt, ↓reduceIte]
        have hemp : { τ : ℝ | (τ, w) ∈ P_minus } = ∅ := by
          ext τ
          exact ⟨fun hτ => False.elim (hu_gt (hPminus_shift τ w u hτ hdu).1), False.elim⟩
        rw [hemp, measure_empty]
  have hH_lo : H_minus ≤ B_fl := by
    dsimp [H_minus]
    have h1 : (1 - ε) / (1 + ε) ≤ 1 := (div_le_one h1pε_pos).mpr (by linarith)
    have h2 : ((1 - ε) / (1 + ε)) ^ 2 ≤ 1 := by
      calc ((1 - ε) / (1 + ε)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 1 := one_pow 2
    exact mul_le_of_le_one_left hBfl_pos.le h2
  have hH_hi : B_fl ≤ H_plus := by
    dsimp [H_plus]
    have h1 : 1 ≤ (1 + ε) / (1 - ε) := (one_le_div h1mε_pos).mpr (by linarith)
    exact le_mul_of_one_le_left hBfl_pos.le (one_le_pow₀ h1)
  have hH_lt : H_minus < H_plus := by
    dsimp [H_minus, H_plus]
    have h1 : (1 - ε) / (1 + ε) < 1 := (div_lt_one h1pε_pos).mpr (by linarith)
    have h2 : 1 < (1 + ε) / (1 - ε) := (one_lt_div h1mε_pos).mpr (by linarith)
    have hlt_base : (1 - ε) / (1 + ε) < (1 + ε) / (1 - ε) := h1.trans h2
    have hsq_lt : ((1 - ε) / (1 + ε)) ^ 2 < ((1 + ε) / (1 - ε)) ^ 2 :=
      pow_lt_pow_left₀ hlt_base (by positivity) (by norm_num)
    exact mul_lt_mul_of_pos_right hsq_lt hBfl_pos
  have harea_lo : shavedYArea B H_minus e x z ≤ shavedYArea B B_fl e x z :=
    MeasureTheory.measureReal_mono (paramYSet_mono_H hH_lo e x z)
      (volume_paramYSet_ne_top hRy0_nn hRf0_pos B_fl e hx1 hz1)
  have harea_hi : shavedYArea B B_fl e x z ≤ shavedYArea B H_plus e x z :=
    MeasureTheory.measureReal_mono (paramYSet_mono_H hH_hi e x z)
      (volume_paramYSet_ne_top hRy0_nn hRf0_pos H_plus e hx1 hz1)
  have hsnd :
      |(∑ u ∈ yActiveUSet B e ℓ m' x z,
          MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))) -
        (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B B_fl e x z| ≤
      (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) *
        (shavedYArea B H_plus e x z - shavedYArea B H_minus e x z) := by
    have hfac_nn : 0 ≤ 1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ)) := by positivity
    have hb_lo := mul_le_mul_of_nonneg_left harea_lo hfac_nn
    have hb_hi := mul_le_mul_of_nonneg_left harea_hi hfac_nn
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  let N_pack := Nat.floor (L ^ 22)
  have hNp_half : (1 / 2 : ℝ) * L ^ 22 ≤ (N_pack : ℝ) :=
    half_pow_le_floor_pow hB (by norm_num : 1 ≤ 22)
  have hNp1 : 1 ≤ N_pack :=
    Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
  have hpow4 : (H_plus / H_minus) ^ N_pack ≤ 4 := by
    have hrat_eq : H_plus / H_minus = ((1 + ε) / (1 - ε)) ^ 4 := by
      dsimp [H_plus, H_minus]
      field_simp [hBfl_pos.ne', h1mε_pos.ne', h1pε_pos.ne']
    have hrat_le : (1 + ε) / (1 - ε) ≤ Real.exp (4 * ε) := by
      have h1 : (1 + ε) / (1 - ε) ≤ 1 + 4 * ε := by
        rw [div_le_iff₀ h1mε_pos]
        have hsq_le : 4 * ε ^ 2 ≤ 2 * ε := by
          calc 4 * ε ^ 2 = (4 * ε) * ε := by ring
            _ ≤ (4 * (1 / 16 : ℝ)) * ε :=
                mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
            _ ≤ 2 * ε := by linarith
        linarith
      exact h1.trans (by linarith [Real.add_one_le_exp (4 * ε)])
    have hexp_le : (((4 * N_pack : ℕ) : ℝ) * (4 * ε)) ≤ 3 / 4 := by
      have hNp_le : (N_pack : ℝ) ≤ L ^ 22 := Nat.floor_le (by positivity)
      calc (((4 * N_pack : ℕ) : ℝ) * (4 * ε))
          = (64 * (N_pack : ℝ)) / L ^ 24 := by dsimp [ε]; push_cast; ring
        _ ≤ (64 * L ^ 22) / L ^ 24 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNp_le (by norm_num))
              (by positivity)
        _ = 64 / L ^ 2 := by field_simp [hL_pos.ne']
        _ ≤ 64 / (32 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_left₀ (by norm_num) hL 2)
        _ ≤ 3 / 4 := by norm_num
    have hexp34 : Real.exp (3 / 4 : ℝ) ≤ 4 := by
      have h1 : (1 / 4 : ℝ) ≤ (Real.exp (3 / 4 : ℝ))⁻¹ := by
        have := Real.add_one_le_exp (-(3 / 4 : ℝ)); rw [Real.exp_neg] at this; linarith
      have hp := Real.exp_pos (3 / 4 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    rw [hrat_eq, ← pow_mul, mul_comm 4 N_pack]
    calc ((1 + ε) / (1 - ε)) ^ (N_pack * 4)
        ≤ (Real.exp (4 * ε)) ^ (N_pack * 4) :=
          pow_le_pow_left₀ (by positivity) hrat_le (N_pack * 4)
      _ = Real.exp (((4 * N_pack : ℕ) : ℝ) * (4 * ε)) := by
          rw [mul_comm N_pack 4, ← Real.exp_nat_mul]
      _ ≤ Real.exp (3 / 4 : ℝ) := Real.exp_le_exp.mpr hexp_le
      _ ≤ 4 := hexp34
  have hHminus_pos : 0 < H_minus := by dsimp [H_minus]; positivity
  have hpack := volume_real_paramYSet_diff_le_packing hRy0_nn hRf0_pos hHminus_pos hH_lt
    he hNp1 hpow4 hx1 hz1
  have h4Hplus_le : 4 * H_plus ≤ 16 * B := by
    have hrat2 : (1 + ε) / (1 - ε) ≤ 2 := by
      rw [div_le_iff₀ h1mε_pos]; linarith
    have hsq4 : ((1 + ε) / (1 - ε)) ^ 2 ≤ 4 := by
      calc ((1 + ε) / (1 - ε)) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hrat2 2
        _ = 4 := by norm_num
    calc 4 * H_plus = 4 * (((1 + ε) / (1 - ε)) ^ 2 * B_fl) := rfl
      _ ≤ 4 * (4 * B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsq4 hBfl_le hBfl_pos.le (by norm_num)) (by norm_num)
      _ = 16 * B := by ring
  have hKd1 : (1 : ℝ) ≤ (K_diag B : ℝ) := by exact_mod_cast (K_diag_ge_one_local hB)
  have hKw1 : (1 : ℝ) ≤ (K_w B : ℝ) := by exact_mod_cast (K_w_ge_one_local hB)
  have hRy_ge_X : X ≤ R_y0 := le_mul_of_one_le_left hX_pos.le hKd1
  have hRf_ge_e : (e : ℝ) ≤ R_f0 := le_mul_of_one_le_left he_pos.le hKw1
  have hbig_area := volume_real_paramYSet_le hB he hx1 hz1 hRy_ge_X hRf_ge_e
    (by linarith [hHminus_pos, hH_lt] : 0 < 4 * H_plus) h4Hplus_le
  have hdiff_bound :
      shavedYArea B H_plus e x z - shavedYArea B H_minus e x z ≤
        (2048 * (e : ℝ) * B) / (L ^ 21 * X ^ 2 * Z ^ 2) := by
    unfold shavedYArea shavedYSet
    calc MeasureTheory.volume.real (paramYSet R_y0 R_f0 H_plus e x z) -
            MeasureTheory.volume.real (paramYSet R_y0 R_f0 H_minus e x z)
        ≤ (1 / (N_pack : ℝ)) *
            ((64 * (e : ℝ) * (4 * H_plus) * L) / (X ^ 2 * Z ^ 2)) :=
          hpack.trans (mul_le_mul_of_nonneg_left hbig_area (by positivity))
      _ ≤ (1 / ((1 / 2 : ℝ) * L ^ 22)) *
            ((64 * (e : ℝ) * (16 * B) * L) / (X ^ 2 * Z ^ 2)) := by
          refine mul_le_mul
            (div_le_div_of_nonneg_left zero_le_one (by positivity) hNp_half) ?_
            (by positivity) (by positivity)
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h4Hplus_le (by positivity)) hL_pos.le
      _ = (2048 * (e : ℝ) * B) / (L ^ 21 * X ^ 2 * Z ^ 2) := by
          field_simp [hL_pos.ne', hX_pos.ne', hZ_pos.ne']; ring
  calc |(∑ u ∈ yActiveUSet B e ℓ m' x z,
          MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))) -
        (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B B_fl e x z|
      ≤ (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) *
          ((2048 * (e : ℝ) * B) / (L ^ 21 * X ^ 2 * Z ^ 2)) :=
        hsnd.trans (mul_le_mul_of_nonneg_left hdiff_bound (by positivity))
    _ ≤ (8192 * (e : ℝ) * B) / (L ^ 21 * (ℓ : ℝ) ^ 2 * (m' : ℝ) * X ^ 2 * Z ^ 2) := by
        have h1 : (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) *
            ((2048 * (e : ℝ) * B) / (L ^ 21 * X ^ 2 * Z ^ 2)) =
            (2048 * (e : ℝ) * B) / (L ^ 21 * (ℓ : ℝ) ^ 2 * (m' : ℝ) * X ^ 2 * Z ^ 2) := by
          field_simp [hL_pos.ne', hℓ_pos.ne', hm'_pos.ne', hX_pos.ne', hZ_pos.ne']
        rw [h1]
        have heb : 0 ≤ (e : ℝ) * B := mul_nonneg he_pos.le hB_pos.le
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        linarith

private lemma abs_shavedYPrimFinset_sub_ySieveTruncArea_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {e k : ℕ} (he : 1 ≤ e) (he_hi : e ≤ Nat.floor B) (hk : 1 ≤ k) (hk_hi : k ≤ K_mob B)
    {x z : ℤ × ℤ} (hx_cop : Int.gcd x.1 x.2 = 1) (hx1 : 1 ≤ MaxNorm2 x) (hz1 : 1 ≤ MaxNorm2 z) :
    |((shavedYPrimFinset B e (e * k) x z).card : ℝ) -
      ySieveTruncFactor B (e * k) * shavedYArea B (Nat.floor B : ℝ) e x z| ≤
    (26000 * B * ((e * k).divisors.card : ℝ)) /
      ((Real.log B) ^ 15 * (k : ℝ) * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hB_ge1 : (1 : ℝ) ≤ B := (by norm_num : (1 : ℝ) ≤ 32 + 1).trans
    ((Real.add_one_le_exp 32).trans hB)
  let L := Real.log B
  have hL : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < L := by linarith
  set m := e * k
  have hm : 1 ≤ m := Nat.mul_pos he hk
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_eq_ek : (m : ℝ) = (e : ℝ) * (k : ℝ) := by dsimp [m]; push_cast; ring
  let X := (MaxNorm2 x : ℝ)
  let Z := (MaxNorm2 z : ℝ)
  have hX_pos : 0 < X := by dsimp [X]; exact_mod_cast hx1
  have hZ_pos : 0 < Z := by dsimp [Z]; exact_mod_cast hz1
  let M_top := max (Nat.floor B) (L_y B)
  have hmob_M :
      ((shavedYPrimFinset B e m x z).card : ℝ) =
        ∑ ℓ ∈ Finset.Icc 1 M_top,
          (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ) := by
    rw [card_shavedYPrimFinset_eq_mobius_sum hB e m hx1]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun ℓ hℓ_M hnot => ?_
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ_M).1
    have hℓ_gt : Nat.floor B < ℓ := by
      by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hℓ1, Nat.le_of_not_lt hle⟩)
    rw [shavedYDivFinset_eq_empty_of_gt_floor hB e m hℓ_gt hx1, Finset.card_empty,
      Nat.cast_zero, mul_zero]
  have hsplit_M : Finset.Icc 1 M_top = Finset.Icc 1 (L_y B) ∪ Finset.Ioc (L_y B) M_top := by
    have hLy_le : L_y B ≤ M_top := le_max_right _ _
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj_M : Disjoint (Finset.Icc 1 (L_y B)) (Finset.Ioc (L_y B) M_top) := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    have a := (Finset.mem_Icc.mp h1).2
    have b := (Finset.mem_Ioc.mp h2).1
    omega
  rw [hsplit_M, Finset.sum_union hdisj_M] at hmob_M
  have htrunc_eq :
      ySieveTruncFactor B m * shavedYArea B (Nat.floor B : ℝ) e x z =
        ∑ ℓ ∈ Finset.Icc 1 (L_y B),
          (ArithmeticFunction.moebius ℓ : ℝ) *
            ((1 / ((ℓ : ℝ) ^ 2 * ((m / Nat.gcd m ℓ : ℕ) : ℝ))) *
              shavedYArea B (Nat.floor B : ℝ) e x z) := by
    unfold ySieveTruncFactor ySieveSeriesTerm
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ_mem => ?_
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem).1
    have hℓ_ne0 : ℓ ≠ 0 := by omega
    simp only [hℓ_ne0, ↓reduceIte]
    set g := Nat.gcd m ℓ
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left ℓ hm
    have hgm' : (g : ℝ) * ((m / g : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m ℓ)
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    have hm'_pos : (0 : ℝ) < ((m / g : ℕ) : ℝ) := by
      have : 1 ≤ m / g := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m ℓ)) hg1
      exact_mod_cast this
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
    rw [← hgm']
    field_simp [hg_pos.ne', hm'_pos.ne', hℓ_pos.ne']
  have hmoeb_abs : ∀ ℓ : ℕ, |(ArithmeticFunction.moebius ℓ : ℝ)| ≤ 1 := abs_moebius_cast_le_one
  have hhead_le :
      |(∑ ℓ ∈ Finset.Icc 1 (L_y B),
          (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ)) -
        ySieveTruncFactor B m * shavedYArea B (Nat.floor B : ℝ) e x z| ≤
      (24960 * B * (m.divisors.card : ℝ)) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2) := by
    rw [htrunc_eq, ← Finset.sum_sub_distrib]
    have hpt : ∀ ℓ ∈ Finset.Icc 1 (L_y B),
        |(ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ) -
          (ArithmeticFunction.moebius ℓ : ℝ) *
            ((1 / ((ℓ : ℝ) ^ 2 * ((m / Nat.gcd m ℓ : ℕ) : ℝ))) *
              shavedYArea B (Nat.floor B : ℝ) e x z)| ≤
        ((8320 * B) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2)) *
          ((Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) := by
      intro ℓ hℓ_mem
      obtain ⟨hℓ1, hℓ_hi⟩ := Finset.mem_Icc.mp hℓ_mem
      rw [← mul_sub, abs_mul]
      set g := Nat.gcd m ℓ
      have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left ℓ hm
      set m' := m / g
      have hgm'_r : (g : ℝ) * (m' : ℝ) = (m : ℝ) :=
        by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m ℓ)
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by
        have : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m ℓ)) hg1
        exact_mod_cast this
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
      have hℓ_L16 : (ℓ : ℝ) ≤ L ^ 16 :=
        (by exact_mod_cast hℓ_hi : (ℓ : ℝ) ≤ (L_y B : ℝ)).trans (Nat.floor_le (by positivity))
      have hb_sl := abs_shavedYDivFinset_sub_sum_yTauSlice_le hB he hm hℓ1 hx_cop hx1 hz1
      have hb_ar := abs_sum_yTauSlice_sub_shavedYArea_le hB he hk hk_hi hℓ1 hℓ_hi hx_cop hx1 hz1
      dsimp only at hb_sl hb_ar
      have h1 : (128 * (e : ℝ) * B * (g : ℝ)) /
            (L ^ 60 * (ℓ : ℝ) * (m : ℝ) * X ^ 2 * Z ^ 2) ≤
          ((128 * B) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2)) * ((g : ℝ) / ((ℓ : ℝ) ^ 2)) := by
        have hL44 : L ^ 15 * (ℓ : ℝ) ≤ L ^ 60 := by
          calc L ^ 15 * (ℓ : ℝ) ≤ L ^ 15 * L ^ 16 :=
                mul_le_mul_of_nonneg_left hℓ_L16 (by positivity)
            _ = L ^ 31 := by ring
            _ ≤ L ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have heq1 : (128 * (e : ℝ) * B * (g : ℝ)) /
            (L ^ 60 * (ℓ : ℝ) * (m : ℝ) * X ^ 2 * Z ^ 2) =
            (128 * B * (g : ℝ) * (ℓ : ℝ)) /
              (L ^ 60 * (k : ℝ) * (ℓ : ℝ) ^ 2 * X ^ 2 * Z ^ 2) := by
          rw [hm_eq_ek]
          field_simp [hL_pos.ne', hℓ_pos.ne', he_pos.ne', hk_pos.ne', hX_pos.ne', hZ_pos.ne']
        rw [heq1]
        have heq2 : ((128 * B) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2)) *
            ((g : ℝ) / ((ℓ : ℝ) ^ 2)) =
            (128 * B * (g : ℝ)) / (L ^ 15 * (k : ℝ) * (ℓ : ℝ) ^ 2 * X ^ 2 * Z ^ 2) := by
          field_simp [hL_pos.ne', hℓ_pos.ne', hk_pos.ne', hX_pos.ne', hZ_pos.ne']
        rw [heq2, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hL44
          (by positivity : 0 ≤ 128 * B * (g : ℝ) * (k : ℝ) * (ℓ : ℝ) ^ 2 * X ^ 2 * Z ^ 2)]
      have h2 : (8192 * (e : ℝ) * B) /
            (L ^ 21 * (ℓ : ℝ) ^ 2 * (m' : ℝ) * X ^ 2 * Z ^ 2) ≤
          ((8192 * B) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2)) * ((g : ℝ) / ((ℓ : ℝ) ^ 2)) := by
        have hL15_21 : L ^ 15 ≤ L ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have heq1 : (8192 * (e : ℝ) * B) /
            (L ^ 21 * (ℓ : ℝ) ^ 2 * (m' : ℝ) * X ^ 2 * Z ^ 2) =
            (8192 * B * (g : ℝ)) /
              (L ^ 21 * (k : ℝ) * (ℓ : ℝ) ^ 2 * X ^ 2 * Z ^ 2) := by
          have : (m' : ℝ) = ((e : ℝ) * (k : ℝ)) / (g : ℝ) := by
            rw [← hm_eq_ek, ← hgm'_r]; field_simp [hg_pos.ne']
          rw [this]
          field_simp [hL_pos.ne', hℓ_pos.ne', hg_pos.ne', he_pos.ne', hk_pos.ne',
            hX_pos.ne', hZ_pos.ne']
        rw [heq1]
        have heq2 : ((8192 * B) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2)) *
            ((g : ℝ) / ((ℓ : ℝ) ^ 2)) =
            (8192 * B * (g : ℝ)) / (L ^ 15 * (k : ℝ) * (ℓ : ℝ) ^ 2 * X ^ 2 * Z ^ 2) := by
          field_simp [hL_pos.ne', hℓ_pos.ne', hk_pos.ne', hX_pos.ne', hZ_pos.ne']
        rw [heq2]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hL15_21 (by positivity))
              (by positivity))
            (by positivity))
          (by positivity)
      let S_sl := ∑ u ∈ yActiveUSet B e ℓ m' x z,
        MeasureTheory.volume.real (yTauSlice B e ℓ m' x z (u : ℝ))
      have htri :
          |((shavedYDivFinset B e m ℓ x z).card : ℝ) -
            (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B (Nat.floor B : ℝ) e x z| ≤
          |((shavedYDivFinset B e m ℓ x z).card : ℝ) - S_sl| +
            |S_sl - (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B (Nat.floor B : ℝ) e x z| := by
        have hid : ((shavedYDivFinset B e m ℓ x z).card : ℝ) -
            (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B (Nat.floor B : ℝ) e x z =
            (((shavedYDivFinset B e m ℓ x z).card : ℝ) - S_sl) +
              (S_sl - (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B (Nat.floor B : ℝ) e x z) := by
          ring
        rw [hid]; exact abs_add_le _ _
      calc |(ArithmeticFunction.moebius ℓ : ℝ)| *
              |((shavedYDivFinset B e m ℓ x z).card : ℝ) -
                (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B (Nat.floor B : ℝ) e x z|
          ≤ 1 * |((shavedYDivFinset B e m ℓ x z).card : ℝ) -
              (1 / ((ℓ : ℝ) ^ 2 * (m' : ℝ))) * shavedYArea B (Nat.floor B : ℝ) e x z| :=
            mul_le_mul_of_nonneg_right (hmoeb_abs ℓ) (abs_nonneg _)
        _ ≤ (((128 * B) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2)) * ((g : ℝ) / ((ℓ : ℝ) ^ 2))) +
              (((8192 * B) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2)) * ((g : ℝ) / ((ℓ : ℝ) ^ 2))) := by
            rw [one_mul]; exact htri.trans (add_le_add (hb_sl.trans h1) (hb_ar.trans h2))
        _ = ((8320 * B) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2)) * ((g : ℝ) / ((ℓ : ℝ) ^ 2)) := by
            ring
    calc |(∑ ℓ ∈ Finset.Icc 1 (L_y B),
            ((ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ) -
              (ArithmeticFunction.moebius ℓ : ℝ) *
                ((1 / ((ℓ : ℝ) ^ 2 * ((m / Nat.gcd m ℓ : ℕ) : ℝ))) *
                  shavedYArea B (Nat.floor B : ℝ) e x z)))|
        ≤ ∑ ℓ ∈ Finset.Icc 1 (L_y B),
            |(ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ) -
              (ArithmeticFunction.moebius ℓ : ℝ) *
                ((1 / ((ℓ : ℝ) ^ 2 * ((m / Nat.gcd m ℓ : ℕ) : ℝ))) *
                  shavedYArea B (Nat.floor B : ℝ) e x z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 (L_y B),
            (((8320 * B) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2)) *
              ((Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2))) :=
          Finset.sum_le_sum hpt
      _ = ((8320 * B) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2)) *
            (∑ ℓ ∈ Finset.Icc 1 (L_y B), (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((8320 * B) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2)) * (3 * (m.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_gcd_div_sq_Icc_le hm _) (by positivity)
      _ = (24960 * B * (m.divisors.card : ℝ)) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2) := by ring
  have htail_le :
      |(∑ ℓ ∈ Finset.Ioc (L_y B) M_top,
          (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ))| ≤
      (1008 * B * (m.divisors.card : ℝ)) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2) := by
    rcases le_or_gt (Nat.floor B) (L_y B) with hM_case | hM_case
    · have hemp : Finset.Ioc (L_y B) M_top = ∅ := by
        have : M_top = L_y B := max_eq_right hM_case
        rw [this]; exact Finset.Ioc_self _
      rw [hemp, Finset.sum_empty, abs_zero]; positivity
    · have hM_eq : M_top = Nat.floor B := max_eq_left hM_case.le
      rw [hM_eq]
      have hLy_half : (1 / 2 : ℝ) * L ^ 16 ≤ (L_y B : ℝ) :=
        half_pow_le_floor_pow hB (by norm_num : 1 ≤ 16)
      have hLy1 : 1 ≤ L_y B :=
        Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
      have hN1 : 1 ≤ Nat.floor B := Nat.floor_pos.mpr hB_ge1
      have hpt : ∀ ℓ ∈ Finset.Ioc (L_y B) (Nat.floor B),
          |(ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ)| ≤
          ((28 * B * L) / ((k : ℝ) * X ^ 2 * Z ^ 2)) *
            ((Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) +
          ((128 * B) / (L ^ 60 * (k : ℝ) * X ^ 2 * Z ^ 2)) *
            ((Nat.gcd m ℓ : ℝ) / (ℓ : ℝ)) := by
        intro ℓ hℓ_mem
        have hℓ_gt := (Finset.mem_Ioc.mp hℓ_mem).1
        have hℓ1 : 1 ≤ ℓ := by omega
        have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        have hc := card_shavedYDivFinset_le hB he he_hi hm hℓ1 hx_cop hx1 hz1
        calc |(ArithmeticFunction.moebius ℓ : ℝ)| * ((shavedYDivFinset B e m ℓ x z).card : ℝ)
            ≤ 1 * ((shavedYDivFinset B e m ℓ x z).card : ℝ) :=
              mul_le_mul_of_nonneg_right (hmoeb_abs ℓ) (Nat.cast_nonneg _)
          _ ≤ (28 * (e : ℝ) * B * L * (Nat.gcd m ℓ : ℝ)) /
                ((ℓ : ℝ) ^ 2 * (m : ℝ) * X ^ 2 * Z ^ 2) +
              (128 * (e : ℝ) * B * (Nat.gcd m ℓ : ℝ)) /
                (L ^ 60 * (ℓ : ℝ) * (m : ℝ) * X ^ 2 * Z ^ 2) := by
              rw [one_mul]; exact hc
          _ = ((28 * B * L) / ((k : ℝ) * X ^ 2 * Z ^ 2)) *
                ((Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) +
              ((128 * B) / (L ^ 60 * (k : ℝ) * X ^ 2 * Z ^ 2)) *
                ((Nat.gcd m ℓ : ℝ) / (ℓ : ℝ)) := by
              rw [hm_eq_ek]
              congr 1 <;>
                field_simp [hL_pos.ne', hℓ_pos.ne', he_pos.ne', hk_pos.ne', hX_pos.ne', hZ_pos.ne']
      have hsq_tail :
          (∑ ℓ ∈ Finset.Ioc (L_y B) (Nat.floor B), (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) ≤
            (4 * (m.divisors.card : ℝ)) / L ^ 16 := by
        calc (∑ ℓ ∈ Finset.Ioc (L_y B) (Nat.floor B), (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2))
            ≤ (2 * (m.divisors.card : ℝ)) / (L_y B : ℝ) :=
              sum_gcd_div_sq_Ioc_le hm hLy1
          _ ≤ (2 * (m.divisors.card : ℝ)) / ((1 / 2 : ℝ) * L ^ 16) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hLy_half
          _ = (4 * (m.divisors.card : ℝ)) / L ^ 16 := by field_simp [hL_pos.ne']; ring
      have hlin_tail :
          (∑ ℓ ∈ Finset.Ioc (L_y B) (Nat.floor B), (Nat.gcd m ℓ : ℝ) / (ℓ : ℝ)) ≤
            7 * (m.divisors.card : ℝ) * L := by
        have hsub_icc : Finset.Ioc (L_y B) (Nat.floor B) ⊆ Finset.Icc 1 (Nat.floor B) := by
          intro ℓ hℓ; obtain ⟨a, b⟩ := Finset.mem_Ioc.mp hℓ
          exact Finset.mem_Icc.mpr ⟨by omega, b⟩
        have hlog_N : ((Nat.log 2 (Nat.floor B) + 1 : ℕ) : ℝ) ≤ 7 * L := by
          refine nat_log2_add_one_le_seven_log hB ?_
          have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
          nlinarith
        calc (∑ ℓ ∈ Finset.Ioc (L_y B) (Nat.floor B), (Nat.gcd m ℓ : ℝ) / (ℓ : ℝ))
            ≤ ∑ ℓ ∈ Finset.Icc 1 (Nat.floor B), (Nat.gcd m ℓ : ℝ) / (ℓ : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun _ _ _ => by positivity
          _ ≤ (m.divisors.card : ℝ) * ((Nat.log 2 (Nat.floor B) + 1 : ℕ) : ℝ) :=
              sum_gcd_div_Icc_le hm hN1
          _ ≤ (m.divisors.card : ℝ) * (7 * L) :=
              mul_le_mul_of_nonneg_left hlog_N (Nat.cast_nonneg _)
          _ = 7 * (m.divisors.card : ℝ) * L := by ring
      have hL15_59 : L ^ 15 ≤ L ^ 59 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc |(∑ ℓ ∈ Finset.Ioc (L_y B) (Nat.floor B),
              (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ))|
          ≤ ∑ ℓ ∈ Finset.Ioc (L_y B) (Nat.floor B),
              |(ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ℓ ∈ Finset.Ioc (L_y B) (Nat.floor B),
              (((28 * B * L) / ((k : ℝ) * X ^ 2 * Z ^ 2)) *
                ((Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) +
              ((128 * B) / (L ^ 60 * (k : ℝ) * X ^ 2 * Z ^ 2)) *
                ((Nat.gcd m ℓ : ℝ) / (ℓ : ℝ))) :=
            Finset.sum_le_sum hpt
        _ = ((28 * B * L) / ((k : ℝ) * X ^ 2 * Z ^ 2)) *
              (∑ ℓ ∈ Finset.Ioc (L_y B) (Nat.floor B), (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) +
            ((128 * B) / (L ^ 60 * (k : ℝ) * X ^ 2 * Z ^ 2)) *
              (∑ ℓ ∈ Finset.Ioc (L_y B) (Nat.floor B), (Nat.gcd m ℓ : ℝ) / (ℓ : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ ((28 * B * L) / ((k : ℝ) * X ^ 2 * Z ^ 2)) *
              ((4 * (m.divisors.card : ℝ)) / L ^ 16) +
            ((128 * B) / (L ^ 60 * (k : ℝ) * X ^ 2 * Z ^ 2)) *
              (7 * (m.divisors.card : ℝ) * L) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hsq_tail (by positivity))
              (mul_le_mul_of_nonneg_left hlin_tail (by positivity))
        _ ≤ (112 * B * (m.divisors.card : ℝ)) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2) +
            (896 * B * (m.divisors.card : ℝ)) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2) := by
            refine add_le_add ?_ ?_
            · apply le_of_eq
              field_simp [hL_pos.ne', hk_pos.ne', hX_pos.ne', hZ_pos.ne']; ring
            · have heq : ((128 * B) / (L ^ 60 * (k : ℝ) * X ^ 2 * Z ^ 2)) *
                  (7 * (m.divisors.card : ℝ) * L) =
                  (896 * B * (m.divisors.card : ℝ)) / (L ^ 59 * (k : ℝ) * X ^ 2 * Z ^ 2) := by
                field_simp [hL_pos.ne', hk_pos.ne', hX_pos.ne', hZ_pos.ne']; ring
              rw [heq]
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hL15_59 (by positivity))
                  (by positivity))
                (by positivity)
        _ = (1008 * B * (m.divisors.card : ℝ)) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2) := by ring
  rw [hmob_M]
  have hid :
      ((∑ ℓ ∈ Finset.Icc 1 (L_y B),
          (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ)) +
        (∑ ℓ ∈ Finset.Ioc (L_y B) M_top,
          (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ))) -
        ySieveTruncFactor B m * shavedYArea B (Nat.floor B : ℝ) e x z =
      ((∑ ℓ ∈ Finset.Icc 1 (L_y B),
          (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ)) -
        ySieveTruncFactor B m * shavedYArea B (Nat.floor B : ℝ) e x z) +
      (∑ ℓ ∈ Finset.Ioc (L_y B) M_top,
        (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ)) := by
    ring
  rw [hid]
  calc |((∑ ℓ ∈ Finset.Icc 1 (L_y B),
            (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ)) -
          ySieveTruncFactor B m * shavedYArea B (Nat.floor B : ℝ) e x z) +
        (∑ ℓ ∈ Finset.Ioc (L_y B) M_top,
          (ArithmeticFunction.moebius ℓ : ℝ) * ((shavedYDivFinset B e m ℓ x z).card : ℝ))|
      ≤ (24960 * B * (m.divisors.card : ℝ)) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2) +
          (1008 * B * (m.divisors.card : ℝ)) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2) :=
        (abs_add_le _ _).trans (add_le_add hhead_le htail_le)
    _ ≤ (26000 * B * (m.divisors.card : ℝ)) / (L ^ 15 * (k : ℝ) * X ^ 2 * Z ^ 2) := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith


/-! ### Subsection 3.4: `ySieveFactor` Convergence, Tail Bound & Global `y`-Area Assembly -/

/-- `ySieveSeriesTerm m` is absolutely summable for every `m ≥ 1`. -/
theorem summable_ySieveSeriesTerm {m : ℕ} (hm : 1 ≤ m) :
    Summable (ySieveSeriesTerm m) := by
  have hp2 : Summable fun ℓ : ℕ => (m : ℝ) * (((ℓ : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (m : ℝ)
  refine Summable.of_norm_bounded hp2 fun ℓ => ?_
  rw [Real.norm_eq_abs]
  unfold ySieveSeriesTerm
  by_cases h0 : ℓ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ℓ),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.gcd m ℓ))]
    have hmoeb : |(ArithmeticFunction.moebius ℓ : ℝ)| ≤ 1 := abs_moebius_cast_le_one ℓ
    have hgcd : (Nat.gcd m ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.gcd_le_left ℓ hm
    calc (|(ArithmeticFunction.moebius ℓ : ℝ)| * (Nat.gcd m ℓ : ℝ)) / ((ℓ : ℝ) ^ 2)
        ≤ (1 * (m : ℝ)) / ((ℓ : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hmoeb hgcd (Nat.cast_nonneg _) zero_le_one) (by positivity)
      _ = (m : ℝ) * (((ℓ : ℝ) ^ 2)⁻¹) := by ring

/-- Explicit tail bound between `ySieveFactor m` and `ySieveTruncFactor B m`. -/
theorem abs_ySieveFactor_sub_ySieveTruncFactor_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {m : ℕ} (hm : 1 ≤ m) :
    |ySieveFactor m - ySieveTruncFactor B m| ≤
      (2 * (m.divisors.card : ℝ)) / ((m : ℝ) * (L_y B : ℝ)) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hLy1 : 1 ≤ L_y B :=
    Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log B))
  let L_cut := L_y B
  let S_L := ∑ ℓ ∈ Finset.Icc 1 L_cut, ySieveSeriesTerm m ℓ
  have hSL_range : S_L = ∑ ℓ ∈ Finset.range (L_cut + 1), ySieveSeriesTerm m ℓ := by
    have hr_eq : Finset.range (L_cut + 1) = insert 0 (Finset.Icc 1 L_cut) := by
      ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr_eq, Finset.sum_insert (by simp)]
    have h0 : ySieveSeriesTerm m 0 = 0 := by simp [ySieveSeriesTerm]
    rw [h0, zero_add]
  have hsum_tendsto :=
    ((summable_ySieveSeriesTerm hm).hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have hf_tendsto :=
    (continuous_abs.tendsto ((∑' ℓ : ℕ, ySieveSeriesTerm m ℓ) - S_L)).comp
      (hsum_tendsto.sub tendsto_const_nhds)
  have hev : ∀ᶠ N in Filter.atTop,
      |(∑ ℓ ∈ Finset.range (N + 1), ySieveSeriesTerm m ℓ) - S_L| ≤
        (2 * (m.divisors.card : ℝ)) / (L_cut : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨L_cut, fun N hNL => ?_⟩
    have hunion : Finset.range (N + 1) = Finset.range (L_cut + 1) ∪ Finset.Ioc L_cut N := by
      ext ℓ; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (L_cut + 1)) (Finset.Ioc L_cut N) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      have a := Finset.mem_range.mp h1
      have b := (Finset.mem_Ioc.mp h2).1
      omega
    rw [hunion, Finset.sum_union hdisj, ← hSL_range, add_sub_cancel_left]
    have hpt : ∀ ℓ ∈ Finset.Ioc L_cut N,
        |ySieveSeriesTerm m ℓ| ≤ (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2) := by
      intro ℓ hℓ
      have hℓ_gt := (Finset.mem_Ioc.mp hℓ).1
      have h0 : ℓ ≠ 0 := by omega
      unfold ySieveSeriesTerm
      simp only [h0, ↓reduceIte, abs_div, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ℓ),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.gcd m ℓ))]
      have hmoeb : |(ArithmeticFunction.moebius ℓ : ℝ)| ≤ 1 := abs_moebius_cast_le_one ℓ
      calc (|(ArithmeticFunction.moebius ℓ : ℝ)| * (Nat.gcd m ℓ : ℝ)) / ((ℓ : ℝ) ^ 2)
          ≤ (1 * (Nat.gcd m ℓ : ℝ)) / ((ℓ : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmoeb (Nat.cast_nonneg _)) (by positivity)
        _ = (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2) := by rw [one_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hpt).trans (sum_gcd_div_sq_Ioc_le hm hLy1))
  have htail : |(∑' ℓ : ℕ, ySieveSeriesTerm m ℓ) - S_L| ≤
      (2 * (m.divisors.card : ℝ)) / (L_cut : ℝ) :=
    le_of_tendsto hf_tendsto hev
  unfold ySieveFactor ySieveTruncFactor
  change |(1 / (m : ℝ)) * (∑' ℓ : ℕ, ySieveSeriesTerm m ℓ) - (1 / (m : ℝ)) * S_L| ≤ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (m : ℝ))]
  calc (1 / (m : ℝ)) * |(∑' ℓ : ℕ, ySieveSeriesTerm m ℓ) - S_L|
      ≤ (1 / (m : ℝ)) * ((2 * (m.divisors.card : ℝ)) / (L_cut : ℝ)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (2 * (m.divisors.card : ℝ)) / ((m : ℝ) * (L_cut : ℝ)) := by ring

private lemma sum_divisors_div_Icc_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc 1 M, (k.divisors.card : ℝ) / (k : ℝ)) ≤
      (((Nat.log 2 M + 1 : ℕ) : ℝ)) ^ 2 := by
  have hrew : ∀ k ∈ Finset.Icc 1 M,
      (k.divisors.card : ℝ) / (k : ℝ) =
        ∑ d ∈ Finset.Icc 1 M, if d ∣ k then (1 : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    obtain ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hk
    have hdiv_eq : (Finset.Icc 1 M).filter (fun d => d ∣ k) = k.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨_, hd⟩ => ⟨hd, by omega⟩,
        fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hk1, (Nat.le_of_dvd hk1 hd).trans hkM⟩, hd⟩⟩
    rw [← Finset.sum_filter, hdiv_eq, Finset.sum_const, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hd_bound : ∀ d ∈ Finset.Icc 1 M,
      (∑ k ∈ Finset.Icc 1 M, if d ∣ k then (1 : ℝ) / (k : ℝ) else 0) ≤
        ((1 : ℝ) / (d : ℝ)) * ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun q : ℕ => d * q) ((Finset.Icc 1 M) : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd1 h
    have hsub : (Finset.Icc 1 M).filter (fun k => d ∣ k) ⊆
        (Finset.Icc 1 M).image (fun q => d * q) := by
      intro k hk
      obtain ⟨hIcc, hdvd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hIcc
      let q := k / d
      have hmul : d * q = k := Nat.mul_div_cancel' hdvd
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hk1 hdvd) hd1
      have hqM : q ≤ M := (Nat.div_le_self k d).trans hkM
      exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqM⟩, hmul⟩
    calc (∑ k ∈ (Finset.Icc 1 M).filter (fun k => d ∣ k), (1 : ℝ) / (k : ℝ))
        ≤ ∑ k ∈ (Finset.Icc 1 M).image (fun q => d * q), (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / ((d * q : ℕ) : ℝ) := Finset.sum_image hinj
      _ = ((1 : ℝ) / (d : ℝ)) * ∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          push_cast; ring
      _ ≤ ((1 : ℝ) / (d : ℝ)) * ((Nat.log 2 M + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_local hM) (by positivity)
  calc (∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M, if d ∣ k then (1 : ℝ) / (k : ℝ) else 0)
      ≤ ∑ d ∈ Finset.Icc 1 M, ((1 : ℝ) / (d : ℝ)) * ((Nat.log 2 M + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum hd_bound
    _ = (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) * ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_mul]
    _ ≤ ((Nat.log 2 M + 1 : ℕ) : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_inv_Icc_le_local hM) (Nat.cast_nonneg _)
    _ = (((Nat.log 2 M + 1 : ℕ) : ℝ)) ^ 2 := by ring

/-- **Step 3 Main Theorem (`y`-Fiber `SL₂(ℤ)` Lattice-to-Integral Reduction)**:
For `B ≥ exp 32`, `(openTriplesFinset B).card` equals the truncated Möbius `y`-area sum over
`1 ≤ e ≤ ⌊B⌋₊`, `1 ≤ k ≤ K_mob B`, and `(x, z) ∈ shavedXZPairs B (e * k)` up to
`O(B (log B)² (log log B)²)`. -/
theorem abs_openTriples_sub_yTruncArea_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, Real.exp 32 ≤ B →
      |((openTriplesFinset B).card : ℝ) -
        ∑ e ∈ Finset.Icc 1 (Nat.floor B),
          ∑ k ∈ Finset.Icc 1 (K_mob B),
            (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
              (∑ xz ∈ shavedXZPairs B (e * k),
                shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)| ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  obtain ⟨C_mob, hC_mob, hmob⟩ := abs_openTriples_sub_two_mobius_main_le
  let C_y : ℝ := 484 * 26000 * 49 * (10 : ℝ) ^ 15 * divisorsPow16Const
  have hCy_pos : 0 < C_y := by
    dsimp [C_y]; have := divisorsPow16Const_ge_one; positivity
  refine ⟨C_mob + C_y, by positivity, ?_⟩
  intro B hB
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  let L := Real.log B
  let LL := Real.log L
  have hL : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < L := by linarith
  have hLL_ge1 : (1 : ℝ) ≤ LL := by
    dsimp [LL]
    have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at this; linarith
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    have he1_le_4 : Real.exp 1 ≤ 4 := by
      calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
        _ ≤ 2 * 2 := mul_le_mul he_half he_half (Real.exp_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have h1 := hmob B hB
  rw [two_mobius_main_eq_sum_shavedYPrim hB] at h1
  have hmoeb_abs : ∀ k : ℕ, |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := abs_moebius_cast_le_one
  have hKmob1 : 1 ≤ K_mob B :=
    Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
  have hlog_Kmob : ((Nat.log 2 (K_mob B) + 1 : ℕ) : ℝ) ≤ 22 * L := by
    let cL := Nat.ceil L
    have hpow2 : ∀ n : ℕ, n ≤ 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ j ih =>
          rw [pow_succ]
          have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          omega
    have hL_pow : L ≤ ((2 ^ cL : ℕ) : ℝ) :=
      (Nat.le_ceil L).trans (by exact_mod_cast hpow2 cL)
    have hKm_pow : K_mob B ≤ 2 ^ (20 * cL) := by
      have hr : (K_mob B : ℝ) ≤ ((2 ^ (20 * cL) : ℕ) : ℝ) := by
        calc (K_mob B : ℝ) ≤ L ^ 20 := Nat.floor_le (by positivity)
          _ ≤ (((2 ^ cL : ℕ) : ℝ)) ^ 20 := pow_le_pow_left₀ hL_pos.le hL_pow 20
          _ = ((2 ^ (20 * cL) : ℕ) : ℝ) := by push_cast; rw [mul_comm 20 cL, pow_mul]
      exact_mod_cast hr
    have hlog_le_n : Nat.log 2 (K_mob B) ≤ 20 * cL := by
      have hp := (Nat.pow_log_le_self 2 (by omega : K_mob B ≠ 0)).trans hKm_pow
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hp
    have hcL_lt : (cL : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_pos.le
    have hlog_r : ((Nat.log 2 (K_mob B) : ℕ) : ℝ) ≤ 20 * (cL : ℝ) := by exact_mod_cast hlog_le_n
    push_cast
    linarith
  have hk_err : ∀ k ∈ Finset.Icc 1 (K_mob B),
      (∑ e ∈ Finset.Icc 1 (Nat.floor B),
        |(ArithmeticFunction.moebius k : ℝ) *
            (∑ xz ∈ shavedXZPairs B (e * k),
              ((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ)) -
          (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
            (∑ xz ∈ shavedXZPairs B (e * k),
              shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)|) ≤
      ((26000 * 49 * (10 : ℝ) ^ 15 * divisorsPow16Const * B) / L ^ 5) *
        ((k.divisors.card : ℝ) / (k : ℝ)) := by
    intro k hk_mem
    obtain ⟨hk1, hk_hi⟩ := Finset.mem_Icc.mp hk_mem
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have he_pt : ∀ e ∈ Finset.Icc 1 (Nat.floor B),
        |(ArithmeticFunction.moebius k : ℝ) *
            (∑ xz ∈ shavedXZPairs B (e * k),
              ((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ)) -
          (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
            (∑ xz ∈ shavedXZPairs B (e * k),
              shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)| ≤
        ((26000 * B) / (L ^ 15 * (k : ℝ))) *
          (∑ xz ∈ shavedXZPairs B (e * k),
            (((e * k).divisors.card : ℝ) /
              ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2))) := by
      intro e he_mem
      obtain ⟨he1, he_hi⟩ := Finset.mem_Icc.mp he_mem
      have hfac :
          (ArithmeticFunction.moebius k : ℝ) *
              (∑ xz ∈ shavedXZPairs B (e * k),
                ((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ)) -
            (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
              (∑ xz ∈ shavedXZPairs B (e * k),
                shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2) =
          (ArithmeticFunction.moebius k : ℝ) *
            (∑ xz ∈ shavedXZPairs B (e * k),
              (((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ) -
                ySieveTruncFactor B (e * k) *
                  shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)) := by
        rw [mul_assoc (ArithmeticFunction.moebius k : ℝ) (ySieveTruncFactor B (e * k)),
            ← mul_sub,
            Finset.mul_sum (shavedXZPairs B (e * k))
              (fun xz => shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)
              (ySieveTruncFactor B (e * k)),
            ← Finset.sum_sub_distrib]
      rw [hfac, abs_mul]
      calc |(ArithmeticFunction.moebius k : ℝ)| *
              |(∑ xz ∈ shavedXZPairs B (e * k),
                (((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ) -
                  ySieveTruncFactor B (e * k) *
                    shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2))|
          ≤ 1 * ∑ xz ∈ shavedXZPairs B (e * k),
              |((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ) -
                ySieveTruncFactor B (e * k) *
                  shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2| :=
            mul_le_mul (hmoeb_abs k) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
        _ ≤ ∑ xz ∈ shavedXZPairs B (e * k),
              (((26000 * B) / (L ^ 15 * (k : ℝ))) *
                (((e * k).divisors.card : ℝ) /
                  ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2))) := by
            rw [one_mul]
            refine Finset.sum_le_sum fun xz hxz => ?_
            obtain ⟨_, hx_c, hz_c, _, _, _, _⟩ := Finset.mem_filter.mp hxz
            have hb := abs_shavedYPrimFinset_sub_ySieveTruncArea_le hB he1 he_hi hk1 hk_hi
              hx_c.1 hx_c.maxNorm2_pos hz_c.maxNorm2_pos
            refine hb.trans (le_of_eq ?_)
            ring
        _ = ((26000 * B) / (L ^ 15 * (k : ℝ))) *
              (∑ xz ∈ shavedXZPairs B (e * k),
                (((e * k).divisors.card : ℝ) /
                  ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2))) := by
            rw [← Finset.mul_sum]
    calc (∑ e ∈ Finset.Icc 1 (Nat.floor B),
            |(ArithmeticFunction.moebius k : ℝ) *
                (∑ xz ∈ shavedXZPairs B (e * k),
                  ((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ)) -
              (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
                (∑ xz ∈ shavedXZPairs B (e * k),
                  shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)|)
        ≤ ((26000 * B) / (L ^ 15 * (k : ℝ))) *
            (∑ e ∈ Finset.Icc 1 (Nat.floor B),
              ∑ xz ∈ shavedXZPairs B (e * k),
                (((e * k).divisors.card : ℝ) /
                  ((MaxNorm2 xz.1 : ℝ) ^ 2 * (MaxNorm2 xz.2 : ℝ) ^ 2))) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum he_pt
      _ ≤ ((26000 * B) / (L ^ 15 * (k : ℝ))) *
            (49 * (10 : ℝ) ^ 15 * divisorsPow16Const * (k.divisors.card : ℝ) * L ^ 10) :=
          mul_le_mul_of_nonneg_left (sum_shavedXZPairs_tau_div_sq_le hB hk1) (by positivity)
      _ = ((26000 * 49 * (10 : ℝ) ^ 15 * divisorsPow16Const * B) / L ^ 5) *
            ((k.divisors.card : ℝ) / (k : ℝ)) := by
          field_simp [hL_pos.ne', hk_pos.ne']
  let S_prim :=
    ∑ e ∈ Finset.Icc 1 (Nat.floor B),
      ∑ k ∈ Finset.Icc 1 (K_mob B),
        (ArithmeticFunction.moebius k : ℝ) *
          (∑ xz ∈ shavedXZPairs B (e * k),
            ((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ))
  let S_area :=
    ∑ e ∈ Finset.Icc 1 (Nat.floor B),
      ∑ k ∈ Finset.Icc 1 (K_mob B),
        (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
          (∑ xz ∈ shavedXZPairs B (e * k),
            shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)
  have hdiff_area : |S_prim - S_area| ≤ C_y * B * L ^ 2 * LL ^ 2 := by
    have hswap : S_prim - S_area =
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          ∑ e ∈ Finset.Icc 1 (Nat.floor B),
            ((ArithmeticFunction.moebius k : ℝ) *
                (∑ xz ∈ shavedXZPairs B (e * k),
                  ((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ)) -
              (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
                (∑ xz ∈ shavedXZPairs B (e * k),
                  shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)) := by
      dsimp [S_prim, S_area]
      rw [← Finset.sum_sub_distrib]
      conv_lhs =>
        arg 2; ext e
        rw [← Finset.sum_sub_distrib]
      exact Finset.sum_comm
    have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
    have hB_div_L3 : B / L ^ 3 ≤ B * L ^ 2 * LL ^ 2 := by
      have h1 : (1 : ℝ) ≤ L ^ 5 * LL ^ 2 := by
        have hL5 : (1 : ℝ) ≤ L ^ 5 := one_le_pow₀ (by linarith)
        have hLL2 : (1 : ℝ) ≤ LL ^ 2 := one_le_pow₀ hLL_ge1
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ L ^ 5 * LL ^ 2 := mul_le_mul hL5 hLL2 zero_le_one (by positivity)
      rw [div_le_iff₀ (by positivity)]
      calc B = B * 1 := (mul_one B).symm
        _ ≤ B * (L ^ 5 * LL ^ 2) := mul_le_mul_of_nonneg_left h1 hB_pos.le
        _ = (B * L ^ 2 * LL ^ 2) * L ^ 3 := by ring
    rw [hswap]
    calc |(∑ k ∈ Finset.Icc 1 (K_mob B),
            ∑ e ∈ Finset.Icc 1 (Nat.floor B),
              ((ArithmeticFunction.moebius k : ℝ) *
                  (∑ xz ∈ shavedXZPairs B (e * k),
                    ((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ)) -
                (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
                  (∑ xz ∈ shavedXZPairs B (e * k),
                    shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)))|
        ≤ ∑ k ∈ Finset.Icc 1 (K_mob B),
            ∑ e ∈ Finset.Icc 1 (Nat.floor B),
              |(ArithmeticFunction.moebius k : ℝ) *
                  (∑ xz ∈ shavedXZPairs B (e * k),
                    ((shavedYPrimFinset B e (e * k) xz.1 xz.2).card : ℝ)) -
                (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
                  (∑ xz ∈ shavedXZPairs B (e * k),
                    shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ((26000 * 49 * (10 : ℝ) ^ 15 * divisorsPow16Const * B) / L ^ 5) *
            (∑ k ∈ Finset.Icc 1 (K_mob B), (k.divisors.card : ℝ) / (k : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hk_err
      _ ≤ ((26000 * 49 * (10 : ℝ) ^ 15 * divisorsPow16Const * B) / L ^ 5) * ((22 * L) ^ 2) :=
          mul_le_mul_of_nonneg_left
            ((sum_divisors_div_Icc_le hKmob1).trans
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_Kmob 2))
            (by positivity)
      _ = C_y * (B / L ^ 3) := by
          dsimp [C_y]; field_simp [hL_pos.ne']; ring
      _ ≤ C_y * (B * L ^ 2 * LL ^ 2) := mul_le_mul_of_nonneg_left hB_div_L3 hCy_pos.le
      _ = C_y * B * L ^ 2 * LL ^ 2 := by ring
  change |((openTriplesFinset B).card : ℝ) - S_area| ≤ _
  have hid : ((openTriplesFinset B).card : ℝ) - S_area =
      (((openTriplesFinset B).card : ℝ) - S_prim) + (S_prim - S_area) := by ring
  rw [hid]
  calc |(((openTriplesFinset B).card : ℝ) - S_prim) + (S_prim - S_area)|
      ≤ |((openTriplesFinset B).card : ℝ) - S_prim| + |S_prim - S_area| := abs_add_le _ _
    _ ≤ C_mob * B * L ^ 2 * LL ^ 2 + C_y * B * L ^ 2 * LL ^ 2 := add_le_add h1 hdiff_area
    _ = (C_mob + C_y) * B * L ^ 2 * LL ^ 2 := by ring

end TruthMines.FanoThreefold43Manin

end
