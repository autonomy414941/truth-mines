import TruthMines.FanSubfieldObstruction.GlynnChartCover
import TruthMines.FanSubfieldObstruction.NrcLineTransport
import TruthMines.FanSubfieldObstruction.NrcTangentRigidity

/-!
# Uniqueness of the infinity-pivot chart line and reduction to the three-pivot chart

Among all `9^3 = 729` normalized `NormalChartLine`s with `pivot = 9`, exactly one
is admissible: `origin = ![0, 0, 0, 0, 0, 1, fin9ToF9 8, fin9ToF9 5, fin9ToF9 1, 0]`
and `direction = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]`, which is projectively equivalent
modulo quartic coordinates to the model rational-tangent line `tangentHeight`.
Every admissible `NormalChartLine` with `pivot = 9` is therefore rigid over every
extension field of `GF(9)`, and `FullNormalHeightRigidity.Statement` reduces
strictly to the `21,585` admissible lines in the three-pivot `Fin 3 × Fin 729 × Fin 729`
chart (`pivot ∈ {6, 7, 8}`).
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity GlynnBoundary

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Origin of the unique admissible `NormalChartLine` with `pivot = 9`. -/
def infinityPivotOrigin : Fin 10 → F9 :=
  ![0, 0, 0, 0, 0, 1, fin9ToF9 8, fin9ToF9 5, fin9ToF9 1, 0]

/-- Direction of any `NormalChartLine` with `pivot = 9`. -/
def infinityPivotDirection : Fin 10 → F9 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def infinityWitnessRow (i : Nat) : Nat :=
  let block : Nat := match i / 128 with
    | 0 => 0xe000810204081020400f042c10b0258a800e18b8204045950008315041c0951e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    | 1 => 0x20c1800000000000000000541021e5408b1600a820e545810e08006041810602183001e083952a04107000408102040810200182060c181060c007041c602022c600040838b0e045950000000000000000004060408401102000c0c3010b021c100060c1820604183000030f042c082
    | 2 => 0x4180860400586721cf0104080010204081020408010084071004402001c30f0e0808b04001062a1c3812a0800000000000000000041810c180438b0008308102008704001060c083010c180020c58b0f020838002040810204081000810b0ee008716001062c681010e2c002060c183
    | 3 => 0x60c182020c180041860b04046070000000000000000000810204081020400102040810204080020408102040810004081020408102000810204081020400102040810204080020408102040810004081020408102000000000000000000b0c08397025c100060c18306041820018306
    | 4 => 0x683022c1c087040030604083010c1800c0c0860702083800204081020408100e01020e1c08f2a00386045810116540020c084070220400000000000000000058302160809b0e00786fc2c1010e080060c18102021830010184080404107000408102040810200b82161c1012e1c003
    | 5 => 0x60c0830602083000c183060c04102001830604180820c00183060c181040c001020408102040800c083060c0410600183060c080820c001060c18301041800000000000000000060c1030604183
    | _ => 0
  (block >>> (7 * (i % 128))) % 128

private def infinityWitnessPoint (i : Nat) : Nat :=
  let block : Nat := match i / 128 with
    | 0 => 0x76777776776877886866768876766767876786777777776888888886888888886888888886888888886888888886888888886888888886888888886777777776
    | 1 => 0x68867777777768878868768888767767877767768888867767777767768788868867888767867887768667777777768678868868688767768887868865688867
    | 2 => 0x77678686788678677777677687878688676887678676787678677777777686788687686888677686777677686878677677777677687776688686877688678888
    | 3 => 0x88876886768786886777777776888886886888886886888886886888886886777776776888886886888886886888886886777777776867886886888886876767
    | 4 => 0x67688867767687767768688867767777767767787868667688767667688768867777777767678868868668867767677867768688867767777767768777868868
    | 5 => 0x86788688686888687676777687688888678677777677687888688686887688676888688677777777688788688
    | _ => 0
  (block >>> (4 * (i % 128))) % 16

private def candOrigin (idx : Fin 729) : Fin 10 → F9 :=
  ![0, 0, 0, 0, 0, 1,
    fin9ToF9 (Fin.ofNat 9 idx.val),
    fin9ToF9 (Fin.ofNat 9 (idx.val / 9)),
    fin9ToF9 (Fin.ofNat 9 (idx.val / 81)),
    0]

private def wRow (idx : Fin 729) : Fin 252 := Fin.ofNat 252 (infinityWitnessRow idx.val)
private def wPt (idx : Fin 729) : Fin 10 := Fin.ofNat 10 (infinityWitnessPoint idx.val)

private def fastLineResidual (g : Fin 10 → F9) (d : Fin 252) (p : Fin 10) : F9 :=
  g p - (weights d p 0 * g (label d 0) +
         weights d p 1 * g (label d 1) +
         weights d p 2 * g (label d 2) +
         weights d p 3 * g (label d 3) +
         weights d p 4 * g (label d 4))

private theorem fastLineResidual_eq (g : Fin 10 → F9) (d : Fin 252) (p : Fin 10) :
    fastLineResidual g d p = lineResidual g d p := by
  simp [fastLineResidual, lineResidual, Fin.sum_univ_five]

private def idxChunk (off : Nat) (j : Fin 243) : Fin 729 := Fin.ofNat 729 (off + j.val)

private theorem by_idxChunk {P : Fin 729 → Prop}
    (h0 : ∀ j, P (idxChunk 0 j)) (h1 : ∀ j, P (idxChunk 243 j)) (h2 : ∀ j, P (idxChunk 486 j))
    (idx : Fin 729) : P idx := by
  by_cases c0 : idx.val < 243
  · have hi : idxChunk 0 ⟨idx.val, c0⟩ = idx := by
      apply Fin.ext; change (0 + idx.val) % 729 = idx.val; rw [Nat.zero_add, Nat.mod_eq_of_lt idx.isLt]
    exact hi ▸ h0 ⟨idx.val, c0⟩
  · by_cases c1 : idx.val < 486
    · have hi : idxChunk 243 ⟨idx.val - 243, by omega⟩ = idx := by
        apply Fin.ext; change (243 + (idx.val - 243)) % 729 = idx.val
        rw [show 243 + (idx.val - 243) = idx.val by omega, Nat.mod_eq_of_lt idx.isLt]
      exact hi ▸ h1 ⟨idx.val - 243, by omega⟩
    · have hi : idxChunk 486 ⟨idx.val - 486, by omega⟩ = idx := by
        apply Fin.ext; change (486 + (idx.val - 486)) % 729 = idx.val
        rw [show 486 + (idx.val - 486) = idx.val by omega, Nat.mod_eq_of_lt idx.isLt]
      exact hi ▸ h2 ⟨idx.val - 486, by omega⟩

private theorem infinity_witness_notMem : ∀ idx : Fin 729,
    idx.val = 134 ∨ (wPt idx).succ ∉ (row (wRow idx)).val := by
  decide +kernel

private theorem infinity_witness_dir_0 : ∀ j, (idxChunk 0 j).val = 134 ∨ fastLineResidual infinityPivotDirection (wRow (idxChunk 0 j)) (wPt (idxChunk 0 j)) = 0 := by decide +kernel
private theorem infinity_witness_dir_1 : ∀ j, (idxChunk 243 j).val = 134 ∨ fastLineResidual infinityPivotDirection (wRow (idxChunk 243 j)) (wPt (idxChunk 243 j)) = 0 := by decide +kernel
private theorem infinity_witness_dir_2 : ∀ j, (idxChunk 486 j).val = 134 ∨ fastLineResidual infinityPivotDirection (wRow (idxChunk 486 j)) (wPt (idxChunk 486 j)) = 0 := by decide +kernel

private theorem infinity_witness_dir (idx : Fin 729) :
    idx.val = 134 ∨ lineResidual infinityPivotDirection (wRow idx) (wPt idx) = 0 := by
  rw [← fastLineResidual_eq]
  exact by_idxChunk
    (P := fun i => i.val = 134 ∨ fastLineResidual infinityPivotDirection (wRow i) (wPt i) = 0)
    infinity_witness_dir_0 infinity_witness_dir_1 infinity_witness_dir_2 idx

private theorem infinity_witness_orig_0 : ∀ j, (idxChunk 0 j).val = 134 ∨ fastLineResidual (candOrigin (idxChunk 0 j)) (wRow (idxChunk 0 j)) (wPt (idxChunk 0 j)) = 0 := by decide +kernel
private theorem infinity_witness_orig_1 : ∀ j, (idxChunk 243 j).val = 134 ∨ fastLineResidual (candOrigin (idxChunk 243 j)) (wRow (idxChunk 243 j)) (wPt (idxChunk 243 j)) = 0 := by decide +kernel
private theorem infinity_witness_orig_2 : ∀ j, (idxChunk 486 j).val = 134 ∨ fastLineResidual (candOrigin (idxChunk 486 j)) (wRow (idxChunk 486 j)) (wPt (idxChunk 486 j)) = 0 := by decide +kernel

private theorem infinity_witness_orig (idx : Fin 729) :
    idx.val = 134 ∨ lineResidual (candOrigin idx) (wRow idx) (wPt idx) = 0 := by
  rw [← fastLineResidual_eq]
  exact by_idxChunk
    (P := fun i => i.val = 134 ∨ fastLineResidual (candOrigin i) (wRow i) (wPt i) = 0)
    infinity_witness_orig_0 infinity_witness_orig_1 infinity_witness_orig_2 idx

private def digit (x : F9) : Fin 9 := Fin.ofNat 9 (x.re.val + 3 * x.im.val)
private theorem digit_spec : ∀ x : F9, fin9ToF9 (digit x) = x := by decide +kernel

private def pack3 (x y z : Fin 9) : Fin 729 :=
  ⟨x.val + 9 * y.val + 81 * z.val, by omega⟩

private theorem pack3_d0 (x y z : Fin 9) : Fin.ofNat 9 (pack3 x y z).val = x := by
  ext; dsimp [pack3, Fin.ofNat]; omega

private theorem pack3_d1 (x y z : Fin 9) : Fin.ofNat 9 ((pack3 x y z).val / 9) = y := by
  ext; dsimp [pack3, Fin.ofNat]; omega

private theorem pack3_d2 (x y z : Fin 9) : Fin.ofNat 9 ((pack3 x y z).val / 81) = z := by
  ext; dsimp [pack3, Fin.ofNat]; omega

private theorem candOrigin_pack3 (x y z : Fin 9) :
    candOrigin (pack3 x y z) =
      ![0, 0, 0, 0, 0, 1, fin9ToF9 x, fin9ToF9 y, fin9ToF9 z, 0] := by
  simp only [candOrigin, pack3_d0, pack3_d1, pack3_d2]

private theorem pack3_eq_134 (x y z : Fin 9)
    (h : (pack3 x y z).val = 134) : x = 8 ∧ y = 5 ∧ z = 1 := by
  dsimp [pack3] at h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Among all `NormalChartLine`s with `pivot = 9`, the unique admissible line
has `origin = infinityPivotOrigin` and `direction = infinityPivotDirection`. -/
theorem unique_admissible_infinity_pivot (line : NormalChartLine)
    (hadm : line.Admissible) (hpiv : line.pivot = 9) :
    line.origin = infinityPivotOrigin ∧ line.direction = infinityPivotDirection := by
  have hdir : line.direction = infinityPivotDirection := by
    have hbef := line.before
    have hp := line.pivot_entry.2
    rw [hpiv] at hbef hp
    funext i
    fin_cases i <;> first | exact hbef _ (by decide) | exact hp
  let x := digit (line.origin 6)
  let y := digit (line.origin 7)
  let z := digit (line.origin 8)
  have horig : line.origin = candOrigin (pack3 x y z) := by
    rw [candOrigin_pack3]
    simp only [x, y, z, digit_spec]
    have hfr (i : Fin 10) (hi : i.val < 5) : line.origin i = 0 := (line.frame ⟨i.val, hi⟩).1
    have hu := line.unit.1
    have hp := line.pivot_entry.1
    rw [hpiv] at hp
    funext i
    fin_cases i <;> first | rfl | exact hfr _ (by decide) | exact hu | exact hp
  let idx := pack3 x y z
  by_cases h134 : idx.val = 134
  · obtain ⟨hx, hy, hz⟩ := pack3_eq_134 x y z h134
    refine ⟨?_, hdir⟩
    rw [horig, candOrigin_pack3, hx, hy, hz]
    rfl
  · exfalso
    have hnm := (infinity_witness_notMem idx).resolve_left h134
    have ho0 := (infinity_witness_orig idx).resolve_left h134
    have hd0 := (infinity_witness_dir idx).resolve_left h134
    rw [← horig] at ho0
    rw [← hdir] at hd0
    rcases hadm (wRow idx) (wPt idx) hnm with h1 | h2
    · exact h1 ho0
    · exact h2 hd0

private def infinityShift : Fin 5 → F9 :=
  ![0, fin9ToF9 4, fin9ToF9 4, fin9ToF9 5, fin9ToF9 8]

private theorem infinity_const_eq : ∀ u : Fin 10,
    infinityPivotOrigin u =
      fin9ToF9 3 * (tangentDirection false u + fin9ToF9 7 * tangentDirection true u) +
        ∑ j : Fin 5, infinityShift j * base u j := by
  decide +kernel

private theorem infinity_lin_eq : ∀ u : Fin 10,
    infinityPivotDirection u =
      fin9ToF9 3 * (fin9ToF9 6 * tangentDirection true u) := by
  decide +kernel

/-- The unique admissible `pivot = 9` chart line belongs to the projective height
class of the model rational-tangent line `tangentHeight`. -/
theorem infinityPivot_sameHeightClass {K : Type*} [Field K]
    (line : NormalChartLine) (hadm : line.Admissible) (hpiv : line.pivot = 9)
    (φ : F9 →+* K) (t : K) :
    SameHeightClass φ (line.eval φ t)
      (tangentHeight φ (φ (fin9ToF9 6) * t + φ (fin9ToF9 7))) := by
  obtain ⟨ho, hd⟩ := unique_admissible_infinity_pivot line hadm hpiv
  have h3ne : φ (fin9ToF9 3) ≠ 0 :=
    (map_ne_zero φ).mpr (by decide : fin9ToF9 3 ≠ 0)
  refine ⟨φ (fin9ToF9 3), h3ne, fun j => φ (infinityShift j), ?_⟩
  funext u
  have hc := congrArg φ (infinity_const_eq u)
  have hl := congrArg φ (infinity_lin_eq u)
  simp only [map_add, map_mul, map_sum] at hc hl
  simp only [NormalChartLine.eval, changeHeight, tangentHeight, ho, hd, hc, hl]
  ring

/-- Complete parent height rigidity on every admissible `pivot = 9` chart line
over every extension field `K` of `GF(9)`. -/
theorem infinity_pivot_rigidity {K : Type*} [Field K]
    (line : NormalChartLine) (hadm : line.Admissible) (hpiv : line.pivot = 9)
    (φ : F9 →+* K) (t : K) (ht : ∀ s : F9, t ≠ φ s) :
    ¬ ReciprocalClass φ (line.eval φ t) ∧
    ¬ (∃ y, InChowdhuryLeftKernel (normalLift φ (line.eval φ t)) 2 y ∧
        ∃ C, C.card = 5 ∧ y C ≠ 0) ∧
    NormalHeightRigid φ (line.eval φ t) := by
  let s : K := φ (fin9ToF9 6) * t + φ (fin9ToF9 7)
  have h6 : fin9ToF9 6 ≠ 0 := by decide
  have hs (z : F9) (hz : s = φ z) : False := by
    apply ht ((z - fin9ToF9 7) / fin9ToF9 6)
    rw [map_div₀, map_sub, eq_div_iff ((map_ne_zero φ).mpr h6)]
    dsimp [s] at hz
    linear_combination hz
  have hclass := infinityPivot_sameHeightClass line hadm hpiv φ t
  obtain ⟨_, hrec, _, hdef⟩ := height_class_invariants φ hclass
  obtain ⟨_, _, hnrec, _, hndef⟩ := tangent_model_classification φ s hs
  have hnr : ¬ ReciprocalClass φ (line.eval φ t) := fun hr => hnrec (hrec.mp hr)
  have hnk :
      ¬ (∃ y, InChowdhuryLeftKernel (normalLift φ (line.eval φ t)) 2 y ∧
          ∃ C, C.card = 5 ∧ y C ≠ 0) := by
    rintro ⟨y, hy, hc⟩
    exact hndef (hdef.mp ⟨y, hc, hy⟩)
  exact ⟨hnr, hnk, ⟨fun hk => (hnk hk).elim, fun hr => (hnr hr).elim⟩⟩

private theorem unpack_o_at : ∀ (p : Fin 3) (x y z : Fin 9) (i : Fin 10),
    GlynnChartCover.height (GlynnChartCover.origin p (pack3 x y z)) i = (![
      ![0, 0, 0, 0, 0, 1, 0, fin9ToF9 x, fin9ToF9 y, fin9ToF9 z],
      ![0, 0, 0, 0, 0, 1, fin9ToF9 x, 0, fin9ToF9 y, fin9ToF9 z],
      ![0, 0, 0, 0, 0, 1, fin9ToF9 x, fin9ToF9 y, 0, fin9ToF9 z]] p : Fin 10 → F9) i := by
  intro p x y z i
  fin_cases p <;> fin_cases i <;>
    first
    | rfl
    | (dsimp [GlynnChartCover.height, GlynnChartCover.origin, pack3]
       try rw [show (0 : F9) = fin9ToF9 0 from rfl]
       try rw [show (1 : F9) = fin9ToF9 1 from rfl]
       apply congrArg fin9ToF9
       ext
       dsimp [Fin.ofNat]
       omega)

private theorem unpack_o (p : Fin 3) (x y z : Fin 9) :
    GlynnChartCover.height (GlynnChartCover.origin p (pack3 x y z)) = ![
      ![0, 0, 0, 0, 0, 1, 0, fin9ToF9 x, fin9ToF9 y, fin9ToF9 z],
      ![0, 0, 0, 0, 0, 1, fin9ToF9 x, 0, fin9ToF9 y, fin9ToF9 z],
      ![0, 0, 0, 0, 0, 1, fin9ToF9 x, fin9ToF9 y, 0, fin9ToF9 z]] p :=
  funext (unpack_o_at p x y z)

private theorem unpack_d_at : ∀ (p : Fin 3) (x y z : Fin 9) (i : Fin 10),
    GlynnChartCover.height (GlynnChartCover.direction p (pack3 x y z)) i = (![
      ![0, 0, 0, 0, 0, 0, 1, fin9ToF9 x, fin9ToF9 y, fin9ToF9 z],
      ![0, 0, 0, 0, 0, 0, 0, 1, fin9ToF9 x, fin9ToF9 y],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, fin9ToF9 x]] p : Fin 10 → F9) i := by
  intro p x y z i
  fin_cases p <;> fin_cases i <;>
    first
    | rfl
    | (dsimp [GlynnChartCover.height, GlynnChartCover.direction, pack3]
       try rw [show (0 : F9) = fin9ToF9 0 from rfl]
       try rw [show (1 : F9) = fin9ToF9 1 from rfl]
       apply congrArg fin9ToF9
       ext
       dsimp [Fin.ofNat]
       omega)

private theorem unpack_d (p : Fin 3) (x y z : Fin 9) :
    GlynnChartCover.height (GlynnChartCover.direction p (pack3 x y z)) = ![
      ![0, 0, 0, 0, 0, 0, 1, fin9ToF9 x, fin9ToF9 y, fin9ToF9 z],
      ![0, 0, 0, 0, 0, 0, 0, 1, fin9ToF9 x, fin9ToF9 y],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, fin9ToF9 x]] p :=
  funext (unpack_d_at p x y z)

/-- Every `NormalChartLine` with `pivot ≠ 9` has `pivot ∈ {6, 7, 8}` and lies in
the three-pivot `Fin 3 × Fin 729 × Fin 729` chart `GlynnChartCover`. -/
theorem three_pivot_chart_of_line (line : NormalChartLine) (hne9 : line.pivot ≠ 9) :
    ∃ (p : Fin 3) (a b : Fin 729), b.val < GlynnChartCover.numDirections p ∧
      line.pivot.val = p.val + 6 ∧
      GlynnChartCover.height (GlynnChartCover.origin p a) = line.origin ∧
      GlynnChartCover.height (GlynnChartCover.direction p b) = line.direction := by
  have fr (i : Fin 10) (hi : i.val < 5) : line.origin i = 0 ∧ line.direction i = 0 :=
    line.frame ⟨i.val, hi⟩
  have pu := line.unit
  have pp := line.pivot_entry
  have before := line.before
  have hgt := line.pivot_gt
  have hlt := line.pivot.isLt
  have hne9v : line.pivot.val ≠ 9 := fun hv => hne9 (Fin.ext hv)
  have casesP : line.pivot = 6 ∨ line.pivot = 7 ∨ line.pivot = 8 := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
    change line.pivot.val = 6 ∨ line.pivot.val = 7 ∨ line.pivot.val = 8
    omega
  rcases casesP with h | h | h
  · rw [h] at pp before
    refine ⟨0, pack3 (digit (line.origin 7)) (digit (line.origin 8)) (digit (line.origin 9)),
      pack3 (digit (line.direction 7)) (digit (line.direction 8)) (digit (line.direction 9)),
      Fin.isLt _, by rw [h]; rfl, ?_, ?_⟩
    · rw [unpack_o]
      simp only [digit_spec]
      funext i
      fin_cases i <;>
        first | rfl | exact (fr _ (by decide)).1.symm | exact pu.1.symm | exact pp.1.symm
    · rw [unpack_d]
      simp only [digit_spec]
      funext i
      fin_cases i <;>
        first | rfl | exact (fr _ (by decide)).2.symm | exact pu.2.symm | exact pp.2.symm
  · rw [h] at pp before
    refine ⟨1, pack3 (digit (line.origin 6)) (digit (line.origin 8)) (digit (line.origin 9)),
      pack3 (digit (line.direction 8)) (digit (line.direction 9)) 0,
      (show ∀ x y : Fin 9, (pack3 x y 0).val < GlynnChartCover.numDirections 1 by decide) _ _,
      by rw [h]; rfl, ?_, ?_⟩
    · rw [unpack_o]
      simp only [digit_spec]
      funext i
      fin_cases i <;>
        first | rfl | exact (fr _ (by decide)).1.symm | exact pu.1.symm | exact pp.1.symm
    · rw [unpack_d]
      simp only [digit_spec]
      funext i
      fin_cases i <;>
        first | exact (before _ (by decide)).symm | exact pp.2.symm | rfl
  · rw [h] at pp before
    refine ⟨2, pack3 (digit (line.origin 6)) (digit (line.origin 7)) (digit (line.origin 9)),
      pack3 (digit (line.direction 9)) 0 0,
      (show ∀ x : Fin 9, (pack3 x 0 0).val < GlynnChartCover.numDirections 2 by decide) _,
      by rw [h]; rfl, ?_, ?_⟩
    · rw [unpack_o]
      simp only [digit_spec]
      funext i
      fin_cases i <;>
        first | rfl | exact (fr _ (by decide)).1.symm | exact pu.1.symm | exact pp.1.symm
    · rw [unpack_d]
      simp only [digit_spec]
      funext i
      fin_cases i <;>
        first | exact (before _ (by decide)).symm | exact pp.2.symm | rfl

/-- `FullNormalHeightRigidity.Statement` reduces strictly to admissible
`NormalChartLine`s in the three-pivot chart (`pivot ∈ {6, 7, 8}`). -/
theorem fullNormalHeightRigidity_iff_three_pivot_lines :
    FullNormalHeightRigidity.Statement ↔
      ∀ (line : NormalChartLine), line.Admissible → line.pivot ≠ 9 →
        ∀ (φ : F9 →+* GaloisField 3 4) (t : GaloisField 3 4), (∀ s : F9, t ≠ φ s) →
          NormalHeightRigid φ (line.eval φ t) := by
  rw [fullNormalHeightRigidity_iff_admissible_lines]
  constructor
  · intro h line hadm _ φ t ht
    exact h line hadm φ t ht
  · intro h line hadm φ t ht
    by_cases hpiv : line.pivot = 9
    · exact (infinity_pivot_rigidity line hadm hpiv φ t ht).2.2
    · exact h line hadm hpiv φ t ht

end TruthMines.FanSubfieldObstruction.NrcSecant
