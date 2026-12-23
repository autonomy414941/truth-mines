module

public import Mathlib.Analysis.Convex.Function
public import TruthMines.FanoThreefold43Manin.PeyreConstant
public import TruthMines.FanoThreefold43Manin.MobiusReduction

/-!
# Step 3: `y`-Fiber `SL₂(ℤ)` Lattice-to-Integral Reduction

Replaces `2 * ∑_{e = 1}^{4 ⌊B⌋₊} ∑_{k = 1}^{K_mob B} μ(k) · #(mainCongruenceTriples B e k)` up to
`O(B (log B)² (log log B)²)` by the continuous `y`-area sum over `(x, z, e, k)` with
`(e * k) ∣ sQuad z x`.
-/

open Finset MeasureTheory Set
open scoped Classical ENNReal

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

end TruthMines.FanoThreefold43Manin

end
