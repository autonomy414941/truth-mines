module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonChessboard
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionAction

/-!
# Rectangular Wilson block placement
Alternate site reflections on every coarse coordinate, with an inverse
exactly for links reversed along their own direction. The construction
uses actual Wilson configurations and the existing axis permutations.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology


abbrev WilsonBlockIndex (M : Fin 4 → ℕ) := Site4D (fun i => 2 * M i)

/-- Simultaneous placement of the positive link index in the selected
coordinate directions. Odd translates reflect the reference block. -/
def placedWilsonLink {L M k : Fin 4 → ℕ} (hL : ∀ i, L i = 2 * (M i * k i))
    (I : Finset (Fin 4)) (t : WilsonBlockIndex M) (e : Link4D L) : Link4D L :=
  (fun i =>
    if i ∈ I then
      if (t i).val % 2 = 0 then e.1 i + wilsonAxisBlockShift (hL i) (t i)
      else (k i : ZMod (L i)) - e.1 i - (if e.2 = i then 1 else 0) +
        wilsonAxisBlockShift (hL i) (t i)
    else e.1 i, e.2)

/-- Pull back a native link configuration by the block reflections and shifts. -/
noncomputable def wilsonBlockMoveOn {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (I : Finset (Fin 4)) (t : WilsonBlockIndex M)
    (U : GaugeConfig N L) : GaugeConfig N L :=
  fun e =>
    if e.2 ∈ I ∧ (t e.2).val % 2 ≠ 0 then (U (placedWilsonLink hL I t e))⁻¹
    else U (placedWilsonLink hL I t e)

theorem continuous_wilsonBlockMoveOn {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (I : Finset (Fin 4)) (t : WilsonBlockIndex M) :
    Continuous (wilsonBlockMoveOn (N := N) hL I t) := by
  apply continuous_pi
  intro e
  by_cases h : e.2 ∈ I ∧ (t e.2).val % 2 ≠ 0
  · have heq : (fun U : GaugeConfig N L => wilsonBlockMoveOn hL I t U e) =
        (fun U => (U (placedWilsonLink hL I t e))⁻¹) := by
      funext U
      exact ite_eq_left h
    rw [heq]
    exact (continuous_apply (placedWilsonLink hL I t e)).inv
  · have heq : (fun U : GaugeConfig N L => wilsonBlockMoveOn hL I t U e) =
        (fun U => U (placedWilsonLink hL I t e)) := by
      funext U
      exact ite_eq_right h
    rw [heq]
    exact continuous_apply _

theorem wilsonBlockMoveOn_union {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) {I J : Finset (Fin 4)} (hIJ : Disjoint I J)
    (t : WilsonBlockIndex M) (U : GaugeConfig N L) :
    wilsonBlockMoveOn hL (I ∪ J) t U =
      wilsonBlockMoveOn hL I t (wilsonBlockMoveOn hL J t U) := by
  funext e
  have hlink : placedWilsonLink hL (I ∪ J) t e =
      placedWilsonLink hL J t (placedWilsonLink hL I t e) := by
    refine Prod.ext ?_ rfl
    funext i
    by_cases hI : i ∈ I
    · have hJ : i ∉ J := fun h => Finset.disjoint_left.mp hIJ hI h
      simp [placedWilsonLink, hI, hJ]
    · by_cases hJ : i ∈ J <;> simp [placedWilsonLink, hI, hJ]
  have hdir : (placedWilsonLink hL I t e).2 = e.2 := rfl
  by_cases hI : e.2 ∈ I
  · have hJ : e.2 ∉ J := fun h => Finset.disjoint_left.mp hIJ hI h
    simp only [wilsonBlockMoveOn, hlink, hdir]
    simp [hI, hJ]
  · by_cases hJ : e.2 ∈ J <;>
      (simp only [wilsonBlockMoveOn, hlink, hdir]; simp [hI, hJ])
    all_goals rfl

theorem wilsonBlockMoveOn_indexes {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (I : Finset (Fin 4))
    {a b : WilsonBlockIndex M} (hab : ∀ i ∈ I, a i = b i) (U : GaugeConfig N L) :
    wilsonBlockMoveOn hL I a U = wilsonBlockMoveOn hL I b U := by
  funext e
  have he : placedWilsonLink hL I a e = placedWilsonLink hL I b e := by
    refine Prod.ext ?_ rfl
    funext i
    by_cases hi : i ∈ I
    · simp only [placedWilsonLink, hi, ↓reduceIte, hab i hi]
    · simp only [placedWilsonLink, hi, ↓reduceIte]
  by_cases hi : e.2 ∈ I
  · simp only [wilsonBlockMoveOn, hi, true_and, hab e.2 hi, he]
  · simp only [wilsonBlockMoveOn, hi, false_and, ↓reduceIte, he]

theorem wilsonBlockMoveOn_slab_supp {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) {I : Finset (Fin 4)} {axis : Fin 4}
    (haxis : axis ∉ I) (t : WilsonBlockIndex M) {U₁ U₂ : GaugeConfig N L}
    (hU : ∀ e : Link4D L,
      (if e.2 = axis then (e.1 axis).val < k axis else (e.1 axis).val ≤ k axis) → U₁ e = U₂ e)
    {e : Link4D L}
    (he : if e.2 = axis then (e.1 axis).val < k axis else (e.1 axis).val ≤ k axis) :
    wilsonBlockMoveOn hL I t U₁ e = wilsonBlockMoveOn hL I t U₂ e := by
  have hme : if (placedWilsonLink hL I t e).2 = axis then
      ((placedWilsonLink hL I t e).1 axis).val < k axis else
      ((placedWilsonLink hL I t e).1 axis).val ≤ k axis := by
    simpa only [placedWilsonLink, haxis, ↓reduceIte] using he
  simp only [wilsonBlockMoveOn, hU _ hme]

private theorem wilsonBlockMoveOn_zeroAxis {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (t : WilsonBlockIndex M) (U : GaugeConfig N L) :
    wilsonBlockMoveOn hL {0} t U =
      if (t 0).val % 2 = 0 then timeShiftConfig (wilsonBlockShift (hL 0) (t 0)) U else
        timeShiftConfig (-(k 0 : ZMod (L 0)))
          (siteReflectConfig (timeShiftConfig (wilsonBlockShift (hL 0) (t 0)) U)) := by
  funext e
  rcases e with ⟨x, ν⟩
  by_cases hp : (t 0).val % 2 = 0
  · rw [ite_eq_left hp, timeShiftConfig_apply]
    have hflip : ¬ (ν ∈ ({0} : Finset (Fin 4)) ∧ (t ν).val % 2 ≠ 0) := by
      intro h
      have heq : ν = 0 := Finset.mem_singleton.mp h.1
      subst ν
      exact h.2 hp
    unfold wilsonBlockMoveOn
    rw [ite_eq_right hflip]
    apply congrArg U
    refine Prod.ext ?_ rfl
    funext i
    by_cases hi : i = 0
    · subst i
      simp [placedWilsonLink, hp, timeShiftSite, wilsonBlockShift]
    · simp [placedWilsonLink, timeShiftSite, hi]
  · rw [ite_eq_right hp, timeShiftConfig_apply]
    unfold siteReflectConfig
    by_cases hν : ν = 0
    · subst ν
      simp only [wilsonBlockMoveOn, Finset.mem_singleton, eq_self, true_and]
      rw [ite_eq_left hp]
      apply congrArg Inv.inv
      rw [timeShiftConfig_apply]
      apply congrArg U
      refine Prod.ext ?_ (by simp [placedWilsonLink, reflectPartnerLink])
      funext i
      by_cases hi : i = 0
      · subst i
        simp only [placedWilsonLink, Finset.mem_singleton, ↓reduceIte, hp, reflectPartnerLink,
          siteReflectShift, timeShiftSite, Function.update_self, wilsonBlockShift]
        ring
      · simp [placedWilsonLink, hi, reflectPartnerLink, siteReflectShift, timeShiftSite]
    · simp only [wilsonBlockMoveOn, Finset.mem_singleton, hν, false_and, ↓reduceIte]
      rw [timeShiftConfig_apply]
      apply congrArg U
      refine Prod.ext ?_ (by simp [placedWilsonLink, reflectPartnerLink, hν])
      funext i
      by_cases hi : i = 0
      · subst i
        simp only [placedWilsonLink, Finset.mem_singleton, ↓reduceIte, hν, hp, reflectPartnerLink,
          siteReflect, timeShiftSite, Function.update_self, wilsonBlockShift]
        ring
      · simp [placedWilsonLink, hi, hν, reflectPartnerLink, siteReflect, timeShiftSite]


private theorem wilsonBlockMoveOn_perm {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (σ : Equiv.Perm (Fin 4))
    (I : Finset (Fin 4)) (t : WilsonBlockIndex M)
    (U' : GaugeConfig N (spacetimePermDim σ L)) :
    let I' := I.map σ.toEmbedding
    let hL' : ∀ i, spacetimePermDim σ L i = 2 * (M (σ.symm i) * k (σ.symm i)) :=
      fun i => hL (σ.symm i)
    let t' : WilsonBlockIndex (fun i => M (σ.symm i)) := fun i => t (σ.symm i)
    pullSpacetimePerm N σ L (wilsonBlockMoveOn hL' I' t' U') =
      wilsonBlockMoveOn hL I t (pullSpacetimePerm N σ L U') := by
  let I' := I.map σ.toEmbedding
  let hL' : ∀ i, spacetimePermDim σ L i = 2 * (M (σ.symm i) * k (σ.symm i)) :=
    fun i => hL (σ.symm i)
  let t' : WilsonBlockIndex (fun i => M (σ.symm i)) := fun i => t (σ.symm i)
  change pullSpacetimePerm N σ L (wilsonBlockMoveOn hL' I' t' U') =
    wilsonBlockMoveOn hL I t (pullSpacetimePerm N σ L U')
  have hm (i : Fin 4) : i ∈ I' ↔ σ.symm i ∈ I := by simp only [I', Finset.mem_map_equiv]
  funext e
  rcases e with ⟨x, ν⟩
  rw [pullSpacetimePerm_apply]
  let e' := (spacetimePermSiteEquiv σ L x, σ ν)
  have hlink : placedWilsonLink hL' I' t' e' =
      spacetimePermLinkEquiv σ L (placedWilsonLink hL I t (x, ν)) := by
    refine Prod.ext ?_ rfl
    funext i
    have heq : σ ν = i ↔ ν = σ.symm i := by
      constructor
      · intro hi
        simpa using congrArg σ.symm hi
      · intro hi
        rw [hi, Equiv.apply_symm_apply]
    change (placedWilsonLink hL' I' t' e').1 i =
      (placedWilsonLink hL I t (x, ν)).1 (σ.symm i)
    simp only [placedWilsonLink, hm, e', heq, t']
    rfl
  have hc : (σ ν ∈ I' ∧ (t' (σ ν)).val % 2 ≠ 0) ↔
      (ν ∈ I ∧ (t ν).val % 2 ≠ 0) := by
    have htval := congrArg (fun j : Fin 4 => (t j).val) (σ.symm_apply_apply ν)
    simp only [hm, t', Equiv.symm_apply_apply, htval]
  have hpull (e₁ : Link4D L) :
      pullSpacetimePerm N σ L U' e₁ = U' (spacetimePermLinkEquiv σ L e₁) := by
    rcases e₁ with ⟨y, μ⟩
    exact pullSpacetimePerm_apply σ U' y μ
  change wilsonBlockMoveOn hL' I' t' U' e' =
    wilsonBlockMoveOn hL I t (pullSpacetimePerm N σ L U') (x, ν)
  simp only [wilsonBlockMoveOn, e', hc, hpull]
  change (if ν ∈ I ∧ (t ν).val % 2 ≠ 0
    then (U' (placedWilsonLink hL' I' t' e'))⁻¹ else U' (placedWilsonLink hL' I' t' e')) = _
  rw [hlink]

private theorem wilsonAxisSlab_place_transport {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (σ : Equiv.Perm (Fin 4))
    (s : ZMod (2 * M (σ.symm 0))) (g : GaugeConfig N L → ℝ)
    (U' : GaugeConfig N (spacetimePermDim σ L)) :
    let i := σ.symm 0
    let hL' : spacetimePermDim σ L 0 = 2 * (M i * k i) := hL i
    wilsonSiteSlabPlace hL' s (fun V => g (pullSpacetimePerm N σ L V)) U' =
      g (wilsonBlockMoveOn hL {i} (Function.update 0 i s) (pullSpacetimePerm N σ L U')) := by
  let i := σ.symm 0
  let hL' : ∀ j, spacetimePermDim σ L j = 2 * (M (σ.symm j) * k (σ.symm j)) :=
    fun j => hL (σ.symm j)
  let t : WilsonBlockIndex M := Function.update 0 i s
  let t' : WilsonBlockIndex (fun j => M (σ.symm j)) := fun j => t (σ.symm j)
  have ht : t' 0 = s := by simp only [t', t, i, Function.update_self]
  have hI : ({i} : Finset (Fin 4)).map σ.toEmbedding = {0} := by simp [i]
  have hperm := wilsonBlockMoveOn_perm hL σ {i} t U'
  change pullSpacetimePerm N σ L (wilsonBlockMoveOn hL'
    (({i} : Finset (Fin 4)).map σ.toEmbedding) t' U') =
      wilsonBlockMoveOn hL {i} t (pullSpacetimePerm N σ L U') at hperm
  rw [hI, wilsonBlockMoveOn_zeroAxis, ht] at hperm
  change wilsonSiteSlabPlace (hL' 0) s (fun V => g (pullSpacetimePerm N σ L V)) U' =
      g (wilsonBlockMoveOn hL {i} t (pullSpacetimePerm N σ L U'))
  rw [← hperm]
  unfold wilsonSiteSlabPlace wilsonBlockSlabReflect
  split_ifs <;> rfl


noncomputable def wilsonAxisBlockPlace {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (i : Fin 4) (s : ZMod (2 * M i))
    (g : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  g (wilsonBlockMoveOn hL {i} (Function.update 0 i s) U)

private theorem wilson_axisBlock_chessboard_perm {N : ℕ} {L M k : Fin 4 → ℕ}
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (σ : Equiv.Perm (Fin 4))
    (g : ZMod (2 * M (σ.symm 0)) → GaugeConfig N L → ℝ)
    (hg_cont : ∀ t, Continuous (g t))
    (hg_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, (if e.2 = σ.symm 0 then (e.1 (σ.symm 0)).val < k (σ.symm 0)
        else (e.1 (σ.symm 0)).val ≤ k (σ.symm 0)) → U₁ e = U₂ e) → g t U₁ = g t U₂) :
    |wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M (σ.symm 0)),
      wilsonAxisBlockPlace hL (σ.symm 0) s (g s) U)| ^ (2 * M (σ.symm 0)) ≤
      (∏ t : ZMod (2 * M (σ.symm 0)), wilsonExpectation N L β
        (fun U => ∏ s : ZMod (2 * M (σ.symm 0)), wilsonAxisBlockPlace hL (σ.symm 0) s (g t) U)) ∧
    ∀ t : ZMod (2 * M (σ.symm 0)), 0 ≤ wilsonExpectation N L β
      (fun U => ∏ s : ZMod (2 * M (σ.symm 0)), wilsonAxisBlockPlace hL (σ.symm 0) s (g t) U) := by
  let i := σ.symm 0
  let L' := spacetimePermDim σ L
  let g' (t : ZMod (2 * M i)) (U' : GaugeConfig N L') := g t (pullSpacetimePerm N σ L U')
  let h0 : L' 0 = 2 * (M i * k i) := hL i
  have hφ : Continuous (pullSpacetimePerm N σ L) := by
    apply continuous_pi
    rintro ⟨x, μ⟩
    simp only [pullSpacetimePerm_apply]
    exact continuous_apply _
  have hc' (t : ZMod (2 * M i)) : Continuous (g' t) := (hg_cont t).comp hφ
  have hs' (t : ZMod (2 * M i)) (U₁ U₂ : GaugeConfig N L')
      (hU : ∀ e : Link4D L', IsClosedPosHalfLink (k i) e → U₁ e = U₂ e) : g' t U₁ = g' t U₂ := by
    apply hg_supp
    rintro ⟨x, ν⟩ he
    rw [pullSpacetimePerm_apply, pullSpacetimePerm_apply]
    apply hU
    have hν : (σ ν = 0) ↔ ν = i := by
      constructor
      · intro h; exact (Equiv.symm_apply_eq σ).2 h.symm |>.symm
      · intro h; rw [h, show i = σ.symm 0 from rfl, Equiv.apply_symm_apply]
    have he' : if ν = i then (x i).val < k i else (x i).val ≤ k i := he
    change if σ ν = 0 then (x i).val < k i else (x i).val ≤ k i
    by_cases h : ν = i
    · rw [ite_eq_left (hν.mpr h)]
      rwa [ite_eq_left h] at he'
    · rw [ite_eq_right (fun hv => h (hν.mp hv))]
      rwa [ite_eq_right h] at he'

  have hb := (wilson_siteBlockSlab_chessboard N L' h0 (hk i) β g' hc' hs').2
  have he (v : ZMod (2 * M i) → ZMod (2 * M i)) :
      wilsonExpectation N L' β (fun U' => ∏ s : ZMod (2 * M i),
        wilsonSiteSlabPlace h0 s (g' (v s)) U') =
      wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M i),
        wilsonAxisBlockPlace hL i s (g (v s)) U) := by
    rw [← wilsonExpectation_pullSpacetimePerm N σ L β]
    congr 1; funext U'
    exact Finset.prod_congr rfl fun s _ => wilsonAxisSlab_place_transport hL σ s (g (v s)) U'
  have hleft : wilsonExpectation N L' β (fun U' => ∏ s : ZMod (2 * M i),
        wilsonSiteSlabPlace h0 s (g' s) U') =
      wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M i),
        wilsonAxisBlockPlace hL i s (g s) U) := he id
  have hright := fun t : ZMod (2 * M i) => he (fun _ => t)
  rw [hleft] at hb
  simpa only [hright] using hb

theorem wilson_axisBlock_chessboard {N : ℕ} {L M k : Fin 4 → ℕ}
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (i : Fin 4)
    (g : ZMod (2 * M i) → GaugeConfig N L → ℝ)
    (hg_cont : ∀ t, Continuous (g t))
    (hg_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, (if e.2 = i then (e.1 i).val < k i
        else (e.1 i).val ≤ k i) → U₁ e = U₂ e) → g t U₁ = g t U₂) :
    |wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M i),
      wilsonAxisBlockPlace hL i s (g s) U)| ^ (2 * M i) ≤
      (∏ t : ZMod (2 * M i), wilsonExpectation N L β
        (fun U => ∏ s : ZMod (2 * M i), wilsonAxisBlockPlace hL i s (g t) U)) ∧
    ∀ t : ZMod (2 * M i), 0 ≤ wilsonExpectation N L β
      (fun U => ∏ s : ZMod (2 * M i), wilsonAxisBlockPlace hL i s (g t) U) := by
  have hp := wilson_axisBlock_chessboard_perm (N := N) hL hk β (Equiv.swap 0 i)
  rw [Equiv.symm_swap, Equiv.swap_apply_left] at hp
  exact hp g hg_cont hg_supp

end TruthMines.Core.MeasureTheory.GaugeTheory
