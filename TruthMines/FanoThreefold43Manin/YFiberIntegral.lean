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

end TruthMines.FanoThreefold43Manin

end
