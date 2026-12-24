module

public import TruthMines.Core.NumberTheory.Analytic.Waring.MajorIntegral
public import TruthMines.Core.NumberTheory.Analytic.Waring.LocalSolubility

/-!
# The Hardy–Littlewood asymptotic in the classical Hua range

The ordered positive-variable count is the full-period Fourier integral.
We take a natural cutoff strictly above the real kth root of the target,
so no simplex boundary is lost. The major and minor arcs give the full
Gamma factor and ordinary singular series with a power-saving error.
-/

@[expose] public section

open Finset MeasureTheory Complex
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- The genuine ordered representation count by positive kth powers.
All positive variables are at most n for k≥1, so this finite domain
loses no representations. -/
noncomputable def waringRepresentationCount (k s n : ℕ) : ℕ :=
  Fintype.card {x : Fin s → Fin n // waringTupleValue k x = (n : ℤ)}

private theorem tuple_coordinate_le {k s N : ℕ} (x : Fin s → Fin N) (i : Fin s) :
    (((x i).val : ℤ)+1)^k ≤ waringTupleValue k x := by
  unfold waringTupleValue
  exact Finset.single_le_sum (f := fun a : Fin s ↦ (((x a).val : ℤ)+1)^k)
    (fun _ _ ↦ by positivity) (mem_univ i)

private theorem count_cutoff {k s n N : ℕ} (hk : 0 < k) (hN : n < N^k) :
    waringRepresentationCount k s n =
      Fintype.card {x : Fin s → Fin N // waringTupleValue k x = (n : ℤ)} := by
  classical
  let T (M : ℕ) := {x : Fin s → Fin M // waringTupleValue k x = (n : ℤ)}
  have hf (x : T n) (i : Fin s) : (x.val i).val < N := by
    have hle := tuple_coordinate_le (k := k) x.val i
    rw [x.property] at hle
    by_contra! h
    have hpow : (N : ℤ)^k ≤ (((x.val i).val : ℤ)+1)^k := by
      gcongr
      exact_mod_cast (show N ≤ (x.val i).val+1 by omega)
    have hn := hpow.trans hle
    exact (not_le.mpr hN) (by exact_mod_cast hn)
  have hg (x : T N) (i : Fin s) : (x.val i).val < n := by
    have hle := tuple_coordinate_le (k := k) x.val i
    rw [x.property] at hle
    have hpow : (((x.val i).val : ℤ)+1) ≤ (((x.val i).val : ℤ)+1)^k := by
      conv_lhs => rw [← pow_one (((x.val i).val : ℤ)+1)]
      exact pow_le_pow_right₀ (by omega) hk
    have hh := hpow.trans hle
    exact (Nat.succ_le_iff.mp (by exact_mod_cast hh))
  apply Fintype.card_congr
  refine ⟨fun x ↦ ⟨fun i ↦ ⟨(x.val i).val,hf x i⟩,x.property⟩,
    fun x ↦ ⟨fun i ↦ ⟨(x.val i).val,hg x i⟩,x.property⟩,?_,?_⟩
  · intro x; apply Subtype.ext; funext i; rfl
  · intro x; apply Subtype.ext; funext i; rfl

private theorem count_integral {k s n N : ℕ} (hk : 0 < k) (hN : n < N^k) :
    (waringRepresentationCount k s n : ℂ) =
      ∫ α in Set.Ioc 0 1, waringExpSum k N α ^ s * (𝐞 (-(α*n)) : ℂ) := by
  rw [count_cutoff hk hN, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [waringExpSum_pow_eq, sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have he (x : Fin s → Fin N) :
        (∫ α in (0 : ℝ)..1, (𝐞 (α*(waringTupleValue k x : ℝ)) : ℂ) *
          (𝐞 (-(α*n)) : ℂ)) = if waringTupleValue k x = (n : ℤ) then 1 else 0 := by
      have hpoint : ∀ α : ℝ,
          (𝐞 (α*(waringTupleValue k x : ℝ)) : ℂ) * (𝐞 (-(α*n)) : ℂ) =
          𝐞 (α*((waringTupleValue k x - (n : ℤ) : ℤ) : ℝ)) := by
        intro α
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 2
        push_cast
        ring
      simp_rw [hpoint, integral_fourierChar_mul_int, sub_eq_zero]
    simp_rw [he, sum_boole, Fintype.card_subtype]
  · intro x _
    exact (by fun_prop : Continuous (fun α : ℝ ↦
      (𝐞 (α*(waringTupleValue k x : ℝ)) : ℂ) * (𝐞 (-(α*n)) : ℂ))).intervalIntegrable 0 1

private noncomputable def gammaConstant (k s : ℕ) : ℝ :=
  Real.Gamma (1+1/(k : ℝ))^s / Real.Gamma ((s : ℝ)/k)

private theorem gammaConstant_pos {k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    0 < gammaConstant k s := by
  unfold gammaConstant
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _)
    (Real.Gamma_pos_of_pos (by positivity))

private theorem power_saving_at_cutoff (k s : ℕ) (hk : 2 ≤ k) (hs : 2^k+1 ≤ s) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ (s : ℝ)-k ∧
      ∀ N n : ℕ, 2 ≤ N → 0 < n → n < N^k →
      ‖(waringRepresentationCount k s n : ℂ) -
        waringSingularSeries k s n *
          ((gammaConstant k s * (n : ℝ)^((s : ℝ)/k-1) : ℝ) : ℂ)‖ ≤
      C*(N : ℝ)^((s : ℝ)-k-η) := by
  let u : ℝ := 1/10
  let r : ℝ := (s : ℝ)/k
  have hsk : k < s := (Nat.lt_two_pow_self.trans_le (by omega : 2^k ≤ s))
  have hkr : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hr : 1 < r := (one_lt_div hkr).mpr (by exact_mod_cast hsk)
  obtain ⟨A,hA,hminor⟩ := waring_minor_arc_integral k s hk hs u (by norm_num [u]) (by norm_num [u])
  obtain ⟨δ,B,hδ,hB,hseries⟩ := waring_singular_series_truncation hk hs
  let η := min (u/((2^k : ℕ):ℝ)) (min (1/2) (min (u*(r-1)) (u*δ)))
  have hη : 0 < η := by dsimp [η,u]; positivity
  have hη₁ : η ≤ u/((2^k : ℕ):ℝ) := min_le_left _ _
  have hη₂ : η ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ u*(r-1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₄ : η ≤ u*δ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηsk : η ≤ (s : ℝ)-k := by
    have h : (k:ℝ)+1 ≤ s := by exact_mod_cast hsk
    linarith
  let G := gammaConstant k s
  have hG : 0 < G := gammaConstant_pos (by omega) (by omega)
  let D : ℝ := 2*3^s/(r-1)
  have hD : 0 < D := by dsimp [D]; positivity
  let C := A + 48*(s : ℝ) + B*D + B*2^δ*G
  refine ⟨C,η,by dsimp [C]; positivity,hη,hηsk,?_⟩
  intro N n hN hn hnN
  let P := (N:ℝ)^u
  let Q := ⌊P⌋₊
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hP : 1 ≤ P := Real.one_le_rpow hN1 (by norm_num [u])
  have hP0 : 0 < P := by linarith
  have hQ : 0 < Q := Nat.floor_pos.mpr hP
  have hQP : P ≤ 2*(Q:ℝ) := by
    have h := Nat.lt_floor_add_one P
    have hQ1 : 1≤(Q:ℝ) := by exact_mod_cast hQ
    dsimp [Q] at hQ1 ⊢
    linarith
  have hPN : 2*P^3 < (N:ℝ)^k := by
    have hN2 : 2 ≤ (N:ℝ) := by exact_mod_cast hN
    have hP3 : P^3 = (N:ℝ)^(3*u) := by dsimp [P]; rw [←Real.rpow_mul_natCast hNr.le]; congr 1; norm_num
    rw [hP3, ← Real.rpow_natCast]
    calc
      _ ≤ N * (N:ℝ)^(3*u) := mul_le_mul_of_nonneg_right hN2 (by positivity)
      _ = (N:ℝ)^(1+3*u) := by rw [Real.rpow_add hNr, Real.rpow_one]
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by dsimp [u]; linarith [show (2:ℝ)≤k by exact_mod_cast hk])
  let T := P/(N:ℝ)^k
  let S := ∑ q ∈ Ioc 0 Q, waringCoefficient k s n q
  let J := ∫ β in -T..T, waringIntegral k N β ^ s * (𝐞 (-(β*n)) : ℂ)
  let M := (gammaConstant k s * (n : ℝ)^(r-1) : ℝ)
  let f := fun α : ℝ ↦ waringExpSum k N α^s*(𝐞 (-(α*n)) : ℂ)
  have hcont : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Set.Ioc 0 1) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmeas := measurableSet_majorArcs (N^k) P
  have hdecomp : (waringRepresentationCount k s n : ℂ) =
      (∫ α in Set.Ioc 0 1 ∩ majorArcs (N^k) P, f α) +
        ∫ α in waringMinorArcs k N P, f α := by
    rw [count_integral (by omega) hnN]
    change (∫ α in Set.Ioc 0 1, f α) = _
    unfold waringMinorArcs
    have hset : Set.Ioc (0:ℝ) 1 ∩ majorArcs (N^k) P ∪
        (Set.Ioc 0 1 \ majorArcs (N^k) P) = Set.Ioc 0 1 := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    rw [← setIntegral_union (Set.disjoint_left.mpr fun x hx hx' ↦ hx'.2 hx.2)
      (measurableSet_Ioc.diff hmeas) (hi.mono_set Set.inter_subset_left) (hi.mono_set Set.sdiff_subset), hset]
  have h1 : ‖∫ α in waringMinorArcs k N P, f α‖ ≤ A*(N:ℝ)^((s:ℝ)-k-η) :=
    (hminor N n (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hA.le)
  have h2 : ‖(∫ α in Set.Ioc 0 1 ∩ majorArcs (N^k) P, f α) - S*J‖ ≤
      48*(s:ℝ)*(N:ℝ)^((s:ℝ)-k-η) := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
    have hmajor := waring_major_arc_integral k l n (by omega) (by omega : 0<N) hP hPN
    rw [show l+1=s from hl.symm] at hmajor
    change ‖_ - S*J‖ ≤ _ at hmajor
    refine hmajor.trans ?_
    have hlR : (l:ℝ)+1 = s := by exact_mod_cast hl.symm
    rw [hlR, ← Real.rpow_natCast (N:ℝ) l, ← Real.rpow_natCast (N:ℝ) k,
      show P^5 = (N:ℝ)^(u*5) by dsimp [P]; rw [← Real.rpow_mul_natCast hNr.le]; norm_num,
      mul_assoc (48*(s:ℝ)), ← Real.rpow_add hNr, mul_div_assoc,
      ← Real.rpow_sub hNr]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1
      (by dsimp [u]; linarith)) (by positivity)
  have h3 : ‖J-(M:ℂ)‖ ≤ D*(N:ℝ)^((s:ℝ)-k-η) := by
    have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
    have hfull := waring_singular_integral (by omega : 0<k) hsk hNr.le hnR
      (by exact_mod_cast hnN : (n:ℝ)<(N:ℝ)^k)
    let g := fun β : ℝ ↦ waringIntegral k N β ^ s * (𝐞 (-(β*n)) : ℂ)
    have hig : Integrable g := by
      refine (integrable_waringIntegral_pow (by omega) hsk hNr.le).norm.mono'
        (((continuous_waringIntegral (by omega) hNr.le).pow _).mul
          (Real.differentiable_fourierChar.continuous.comp ((continuous_id.mul continuous_const).neg))).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall (fun β ↦ by simp [g])
    have hfull' : (∫ β : ℝ,g β) = (M:ℂ) := by
      simpa only [g,M,gammaConstant,r,neg_mul] using hfull
    have hT : 0<T := by dsimp [T]; positivity
    have hJ : J = ∫ β in Set.Icc (-T) T, g β := by
      unfold J g
      rw [intervalIntegral.integral_of_le (by linarith),integral_Icc_eq_integral_Ioc]
    rw [hJ,←hfull',←integral_add_compl measurableSet_Icc hig]
    rw [show (∫ β in Set.Icc (-T) T, g β) -
      ((∫ β in Set.Icc (-T) T, g β)+(∫ β in (Set.Icc (-T) T)ᶜ, g β)) =
        -(∫ β in (Set.Icc (-T) T)ᶜ, g β) by ring,norm_neg]
    have htail := waringIntegral_tail (by omega : 0<k) hsk hNr.le hT (n:ℝ)
    refine (by simpa only [neg_mul] using htail : ‖∫ β in (Set.Icc (-T) T)ᶜ,g β‖ ≤ _).trans ?_
    have hpow : T^(1-r) = (N:ℝ)^((s:ℝ)-k+u*(1-r)) := by
      dsimp [T,P]
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hNr.le,
        ← Real.rpow_natCast_mul hNr.le, ← Real.rpow_sub hNr]
      congr 1
      dsimp [r]
      field_simp
      ring
    change 2*3^s*T^(1-r)/(r-1) ≤ _
    rw [hpow]
    calc
      _ = D*(N:ℝ)^((s:ℝ)-k+u*(1-r)) := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hD.le
  obtain ⟨hSerr,hS⟩ := hseries n Q hQ
  have hM : ‖(M:ℂ)‖ ≤ G*(N:ℝ)^((s:ℝ)-k) := by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (by dsimp [M]; positivity)]
    change G*(n:ℝ)^(r-1) ≤ _
    have hnR : (n:ℝ)≤(N:ℝ)^k := by exact_mod_cast hnN.le
    calc
      _ ≤ G*((N:ℝ)^k)^(r-1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hnR (by linarith)) hG.le
      _ = _ := by rw [← Real.rpow_natCast_mul hNr.le]; congr 2; dsimp [r]; field_simp
  have h4 : ‖(S-waringSingularSeries k s n)*(M:ℂ)‖ ≤
      B*2^δ*G*(N:ℝ)^((s:ℝ)-k-η) := by
    have hSerr' : ‖S-waringSingularSeries k s n‖ ≤ B*2^δ*(N:ℝ)^(-u*δ) := by
      rw [norm_sub_rev]
      refine hSerr.trans ?_
      have hQbound : (P/2)^δ ≤ (Q:ℝ)^δ :=
        Real.rpow_le_rpow (by positivity) (by linarith) hδ.le
      calc
        _ ≤ B/(P/2)^δ := div_le_div_of_nonneg_left hB.le (by positivity) hQbound
        _ = _ := by
          rw [Real.div_rpow hP0.le (by norm_num), div_div_eq_mul_div,
            show -u*δ = -(u*δ) by ring, Real.rpow_neg hNr.le, Real.rpow_mul hNr.le]
          dsimp [P]
          ring
    rw [norm_mul]
    calc
      _ ≤ (B*2^δ*(N:ℝ)^(-u*δ))*(G*(N:ℝ)^((s:ℝ)-k)) :=
        mul_le_mul hSerr' hM (norm_nonneg _) (by positivity)
      _ = B*2^δ*G*(N:ℝ)^((s:ℝ)-k-u*δ) := by
        rw [show (s:ℝ)-k-u*δ=(-u*δ)+((s:ℝ)-k) by ring,Real.rpow_add hNr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1
        (by linarith)) (by positivity)
  let major := ∫ α in Set.Ioc 0 1 ∩ majorArcs (N^k) P, f α
  let minor := ∫ α in waringMinorArcs k N P, f α
  rw [hdecomp]
  change ‖major+minor-waringSingularSeries k s n*(M:ℂ)‖ ≤ _
  rw [show major+minor-waringSingularSeries k s n*(M:ℂ) =
    ((minor+(major-S*J))+S*(J-(M:ℂ)))+(S-waringSingularSeries k s n)*(M:ℂ) by ring]
  calc
    _ ≤ ‖minor‖+‖major-S*J‖+‖S*(J-(M:ℂ))‖+‖(S-waringSingularSeries k s n)*(M:ℂ)‖ := by
      exact (norm_add_le _ _).trans (add_le_add_left
        ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
    _ ≤ A*(N:ℝ)^((s:ℝ)-k-η)+48*(s:ℝ)*(N:ℝ)^((s:ℝ)-k-η)+
      B*(D*(N:ℝ)^((s:ℝ)-k-η))+B*2^δ*G*(N:ℝ)^((s:ℝ)-k-η) := by
      have hSJ : ‖S*(J-(M:ℂ))‖ ≤ B*(D*(N:ℝ)^((s:ℝ)-k-η)) := by
        rw [norm_mul]
        exact mul_le_mul hS h3 (norm_nonneg _) hB.le
      exact add_le_add (add_le_add (add_le_add h1 h2) hSJ) h4
    _ = _ := by dsimp [C]; ring

/-- The classical Hardy–Littlewood asymptotic for every degree k≥2 and
s≥2^k+1, with the ordinary infinite singular series and power saving. -/
theorem waring_asymptotic (k s : ℕ) (hk : 2 ≤ k) (hs : 2^k+1 ≤ s) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n →
      ‖(waringRepresentationCount k s n : ℂ) -
        waringSingularSeries k s n *
          ((Real.Gamma (1+1/(k:ℝ))^s / Real.Gamma ((s:ℝ)/k) *
            (n:ℝ)^((s:ℝ)/k-1) : ℝ) : ℂ)‖ ≤ C*(n:ℝ)^((s:ℝ)/k-1-δ) := by
  obtain ⟨C,η,hC,hη,hηsk,hbound⟩ := power_saving_at_cutoff k s hk hs
  let a : ℝ := (s:ℝ)-k-η
  have ha : 0≤a := by dsimp [a]; linarith
  have hkR : 0 < (k:ℝ) := by positivity
  refine ⟨C*2^a,η/k,by positivity,by positivity,?_⟩
  intro n hn
  let x : ℝ := (n:ℝ)^(1/(k:ℝ))
  let N := ⌊x⌋₊+1
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hx1 : 1≤x := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hN : 2≤N := by dsimp [N]; have := Nat.floor_pos.mpr hx1; omega
  have hxN : x < N := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one x
  have hN2 : (N:ℝ) ≤ 2*x := by dsimp [N]; push_cast; linarith [Nat.floor_le (by positivity : 0≤x)]
  have hxp : x^k=(n:ℝ) := by
    dsimp [x]; rw [← Real.rpow_mul_natCast hnR.le, show (1/(k:ℝ))*(k:ℝ)=1 by field_simp, Real.rpow_one]
  have hnN : n<N^k := by
    have h := pow_lt_pow_left₀ hxN (by positivity : 0≤x) (show k≠0 by omega)
    rw [hxp] at h
    exact_mod_cast h
  have hb := hbound N n hN hn hnN
  exact hb.trans (by
    change C*(N:ℝ)^a ≤ C*2^a*(n:ℝ)^((s:ℝ)/k-1-η/k)
    calc
      _ ≤ C*(2*x)^a := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hN2 ha) hC.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        dsimp [x]
        rw [←Real.rpow_mul hnR.le, mul_assoc]
        congr 2
        dsimp [a]
        field_simp)

end TruthMines.Core.NumberTheory.Analytic
