module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.Holonomy
import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Four-axis straight holonomy and exact Haar transport

Coarse links are actual ordered fine holonomies. A lift of each coarse
left translation to the first fine links proves that the coarse map
preserves the product Haar law exactly.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory

noncomputable section

/-- Fine dimensions for blocking by the same integer factor in all four
directions. No extra large-field cutoff or gauge choice is made. -/
@[reducible] def straightBlockFineDim (b : ℕ) (L : Fin 4 → ℕ) (μ : Fin 4) : ℕ := b * L μ

instance straightBlockFineDim_neZero (b : ℕ) (L : Fin 4 → ℕ)
    [NeZero b] [∀ μ, NeZero (L μ)] (μ : Fin 4) : NeZero (straightBlockFineDim b L μ) :=
  ⟨mul_ne_zero (NeZero.ne b) (NeZero.ne (L μ))⟩

/-- Lift a coarse site to the aligned fine sublattice before a translation. -/
def straightBlockBase {L : Fin 4 → ℕ} (b : ℕ) (x : Site4D L) :
    Site4D (straightBlockFineDim b L) :=
  fun μ => ((b * (x μ).val : ℕ) : ZMod (straightBlockFineDim b L μ))

/-- Integer scaling into the refined cyclic coordinate. -/
def alignedWilsonCoordinate (b l : ℕ) : ZMod l →+ ZMod (b * l) :=
  ZMod.lift l ⟨(AddMonoidHom.mulRight (b : ZMod (b*l))).comp (Int.castAddHom (ZMod (b*l))), by
    change (((l : ℤ) : ZMod (b*l))) * (b : ZMod (b*l)) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, Nat.mul_comm l b, ZMod.natCast_self]⟩

theorem alignedWilsonCoordinate_natCast (b l n : ℕ) :
    alignedWilsonCoordinate b l (n : ZMod l) = ((b*n : ℕ) : ZMod (b*l)) := by
  rw [← Int.cast_natCast (R := ZMod l) n, alignedWilsonCoordinate, ZMod.lift_coe]
  change (((n : ℤ) : ZMod (b*l))) * (b : ZMod (b*l)) = _
  simp only [Int.cast_natCast, Nat.cast_mul, mul_comm]

theorem straightBlockBase_coordinate {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (b : ℕ) (x : Site4D L) (i : Fin 4) :
    straightBlockBase b x i = alignedWilsonCoordinate b (L i) (x i) := by
  exact (alignedWilsonCoordinate_natCast b (L i) (x i).val).symm.trans
    (congrArg (alignedWilsonCoordinate b (L i)) (ZMod.natCast_zmod_val (x i)))

private theorem straightBlockBase_shift {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) (x : Site4D L) (μ : Fin 4) :
    straightBlockBase b (shiftSite x μ) = shiftSiteN (straightBlockBase b x) μ b := by
  funext i
  rw [shiftSiteN_coord]
  by_cases h : i = μ
  · subst i
    have hcast : (((x μ).val+1 : ℕ) : ZMod (L μ)) = x μ+1 := by
      simp
    have hval : (x μ + 1).val = ((x μ).val + 1) % L μ :=
      (congrArg ZMod.val hcast.symm).trans (ZMod.val_natCast _ _)
    simp only [straightBlockBase, shiftSite, Function.update_self, hval, ↓reduceIte]
    rw [← Nat.mul_mod_mul_left b (x μ).val.succ (L μ)]
    change (((b * ((x μ).val+1)) % (b*L μ) : ℕ) : ZMod (b*L μ)) =
      ((b*(x μ).val : ℕ) : ZMod (b*L μ)) + (b : ZMod (b*L μ))
    rw [ZMod.natCast_mod, Nat.mul_add, Nat.mul_one, Nat.cast_add]
  · simp [straightBlockBase, shiftSite, h]

private theorem shiftSiteN_add_translate {L : Fin 4 → ℕ} (x s : Site4D L) (μ : Fin 4) (n : ℕ) :
    shiftSiteN (x+s) μ n = shiftSiteN x μ n + s := by
  induction n generalizing x with
  | zero => simp [shiftSiteN_zero]
  | succ n ih => rw [shiftSiteN_succ, ← shiftSite_add, ih, ← shiftSiteN_succ]

/-- Coarse link variables given by actual ordered fine holonomies.
The fine offset controls the origin of the blocking. -/
def straightBlockConfig {N : ℕ} {L : Fin 4 → ℕ} (b : ℕ)
    (s : Site4D (straightBlockFineDim b L)) (U : GaugeConfig N (straightBlockFineDim b L)) :
    GaugeConfig N L :=
  fun e => straightHolonomy U e.2 b (straightBlockBase b e.1 + s)

theorem straightBlockConfig_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) (s : Site4D (straightBlockFineDim b L)) (U : GaugeConfig N (straightBlockFineDim b L))
    (g : Site4D (straightBlockFineDim b L) → SUN N) :
    straightBlockConfig b s (gaugeTransform g U) =
      gaugeTransform (fun x => g (straightBlockBase b x+s)) (straightBlockConfig b s U) := by
  funext ⟨x,μ⟩
  simp only [straightBlockConfig, straightHolonomy_gaugeTransform, gaugeTransform,
    straightBlockBase_shift, shiftSiteN_add_translate]

private theorem continuous_straightHolonomy {N : ℕ} {L : Fin 4 → ℕ} (μ : Fin 4)
    (n : ℕ) (x : Site4D L) : Continuous (fun U : GaugeConfig N L => straightHolonomy U μ n x) := by
  induction n generalizing x with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_apply (x,μ)).mul (ih (shiftSite x μ))

theorem continuous_straightBlockConfig {N : ℕ} {L : Fin 4 → ℕ} (b : ℕ)
    (s : Site4D (straightBlockFineDim b L)) :
    Continuous (straightBlockConfig (N := N) b s) :=
  continuous_pi fun e => continuous_straightHolonomy e.2 b (straightBlockBase b e.1+s)


theorem straightBlockBase_val {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) [NeZero b] (x : Site4D L) (μ : Fin 4) :
    ((straightBlockBase b x) μ).val = b * (x μ).val :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (Nat.pos_of_ne_zero (NeZero.ne b)))

/-- A slot strictly inside an aligned coarse link never wraps its fine
coordinate. Its transverse coordinates are unchanged. -/
theorem straightBlockBase_shiftSiteN_val {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (b : ℕ) [NeZero b] (x : Site4D L) (μ : Fin 4) {j : ℕ} (hb : j < b) (i : Fin 4) :
    (shiftSiteN (straightBlockBase b x) μ j i).val =
      b * (x i).val + (if i = μ then j else 0) := by
  rw [shiftSiteN_coord]
  by_cases hi : i = μ
  · subst i
    rw [ite_eq_left rfl, ite_eq_left rfl]
    change ((((b * (x μ).val : ℕ) : ZMod (b*L μ)) + (j : ZMod (b*L μ))).val) = _
    rw [← Nat.cast_add]
    apply ZMod.val_natCast_of_lt
    calc
      _ < b * (x μ).val + b := Nat.add_lt_add_left hb _
      _ = b * ((x μ).val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ b * L μ := Nat.mul_le_mul_left b (ZMod.val_lt (x μ))
  · simp [hi, straightBlockBase_val]

private theorem straightBlockBase_injective {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) [NeZero b] : Function.Injective (straightBlockBase (L := L) b) := by
  intro x y h
  funext μ
  apply ZMod.val_injective
  have h' := congrArg (fun z : Site4D (straightBlockFineDim b L) => (z μ).val) h
  simp only [straightBlockBase_val] at h'
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne b)) h'

private theorem straightBlockBase_not_mem_inside {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) [NeZero b] (x : Site4D L) (μ : Fin 4) {j : ℕ} (hj : 0 < j) (hb : j < b) :
    ¬∃ y, straightBlockBase b y = shiftSiteN (straightBlockBase b x) μ j := by
  rintro ⟨y, hy⟩
  have he := congrArg (fun z : Site4D (straightBlockFineDim b L) => (z μ).val) hy
  rw [straightBlockBase_val, straightBlockBase_shiftSiteN_val b x μ hb μ, ite_eq_left rfl] at he
  have hh : 0 = j := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hb] using congrArg (fun q => q % b) he
  omega

/-- Insert prescribed left multipliers in only the first link of each
coarse path. Products of the other links are left unchanged. -/
private noncomputable def straightBlockLeftLift {N : ℕ} {L : Fin 4 → ℕ}
    (b : ℕ) (V : GaugeConfig N L) : GaugeConfig N (straightBlockFineDim b L) :=
  fun e => by
    classical
    exact if h : ∃ x, straightBlockBase b x = e.1 then V (h.choose, e.2) else 1

private theorem straightBlockConfig_mul_leftLift {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b]
    (V : GaugeConfig N L) (U : GaugeConfig N (straightBlockFineDim b L)) :
    straightBlockConfig b 0 (straightBlockLeftLift b V * U) =
      V * straightBlockConfig b 0 U := by
  funext ⟨x, μ⟩
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  let z := straightBlockBase b x
  have hbase : ∃ y, straightBlockBase b y = z := ⟨x, rfl⟩
  have hleft : straightBlockLeftLift b V (z,μ) = V (x,μ) := by
    classical
    unfold straightBlockLeftLift
    rw [dite_eq_left hbase, straightBlockBase_injective b hbase.choose_spec]
  have hrest :
      straightHolonomy (straightBlockLeftLift b V * U) μ k (shiftSite z μ) =
        straightHolonomy U μ k (shiftSite z μ) := by
    apply straightHolonomy_congr_slots
    intro j hj
    have hn := straightBlockBase_not_mem_inside b x μ (Nat.zero_lt_succ j) (hk ▸ Nat.succ_lt_succ hj)
    have hval : straightBlockLeftLift b V (shiftSiteN (shiftSite z μ) μ j, μ) = 1 := by
      classical
      have hn' : ¬∃ y, straightBlockBase b y = shiftSiteN (shiftSite z μ) μ j := by
        simpa only [z, shiftSiteN_succ] using hn
      simp only [straightBlockLeftLift, dite_eq_right hn']
    rw [Pi.mul_apply, hval, one_mul]
  change straightHolonomy (straightBlockLeftLift b V * U) μ b (z+0) =
    V (x,μ) * straightHolonomy U μ b (z+0)
  have hword (W : GaugeConfig N (straightBlockFineDim b L)) :
      straightHolonomy W μ b z = W (z, μ) * straightHolonomy W μ k (shiftSite z μ) :=
    (congrArg (fun j => straightHolonomy W μ j z) hk).trans rfl
  rw [add_zero, hword, hword, Pi.mul_apply, hleft, hrest, mul_assoc]

/-- Straight block holonomy takes the fine independent Haar law exactly
to the coarse independent Haar law. A lift of every coarse left
translation is a fine left translation, so Haar uniqueness applies.
The lattice periods can differ. Each coarse link uses exactly the
aligned subdivision of that link. -/
theorem measurePreserving_straightBlockConfig_configHaar {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b] :
    MeasurePreserving (straightBlockConfig b 0)
      (configHaar N (straightBlockFineDim b L)) (configHaar N L) := by
  let B := straightBlockConfig (N := N) (L := L) b 0
  let P := configHaar N (straightBlockFineDim b L)
  let Q := P.map B
  have hB : Measurable B := (continuous_straightBlockConfig b 0).measurable
  have : IsProbabilityMeasure Q := ⟨by rw [Measure.map_apply hB MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant Q := by
    constructor
    intro V
    have hFine := measurePreserving_mul_left P (straightBlockLeftLift b V)
    rw [show Measure.map (V * ·) Q = P.map ((V * ·) ∘ B) from
      Measure.map_map (measurable_const.mul measurable_id) hB,
      show (V * ·) ∘ B = B ∘ (straightBlockLeftLift b V * ·) from
        funext fun U => (straightBlockConfig_mul_leftLift b V U).symm,
      ← Measure.map_map hB hFine.measurable, hFine.map_eq]
  have hHaar (R : Measure (GaugeConfig N L)) [Measure.IsMulLeftInvariant R]
      [IsProbabilityMeasure R] : Measure.IsHaarMeasure R :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior R Set.univ isCompact_univ
      (by simp) (by simp) (by simp)
  have := hHaar Q
  have := hHaar (configHaar N L)
  exact ⟨hB, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

end

end TruthMines.Core.MeasureTheory.GaugeTheory

end
