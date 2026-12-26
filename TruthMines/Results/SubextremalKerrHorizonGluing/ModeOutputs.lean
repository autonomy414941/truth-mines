module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeInput

/-! # Resonant source profiles at the first and second moments -/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness Filter Set Topology


variable (b : ℝ) (hb : |b| < 1) {m : ℤ} {R S : DoubleNullJetData4}

/-- The response at the first resonance, before adding the two incident channels. -/
def responseQ (H : Wave (unitKerrKappa b) (-unitKerrKappa b) m R S) (i : Fin 3) :
    Symbol (unitKerrKappa b) 0 m (fun x => cylF2RHS b R x i) (fun x => cylF2RHS b S x i) := by
  let G := kerr b hb
  let h := kerrRegular b
  exact (G.second h (G.stageOne h H (-unitKerrKappa b)) i).castRate (neg_add_cancel _)

/-- The second resonance is reached after four transport steps. -/
def responseP (H : Wave (unitKerrKappa b) (-2 * unitKerrKappa b) m R S) (i : Fin 3) :
    Symbol (unitKerrKappa b) 0 m (fun x => cylF5RHS b R x i) (fun x => cylF5RHS b S x i) := by
  let G := kerr b hb
  let h := kerrRegular b
  let H₁ := G.stageOne h H (-2 * unitKerrKappa b)
  let H₂ := G.stageTwo h H₁ (-unitKerrKappa b)
  let H₃ := G.stageThree h H₂ (-unitKerrKappa b)
  exact (G.fifth h (G.stageFour h H₃) i).castRate (by ring)

def sourceP (H : Wave (unitKerrKappa b) (-2 * unitKerrKappa b) m R S) (z : ℝ) : ℂ × ℂ :=
  let F := responseP b hb H
  (↑(cylKerrG22_1D b z)⁻¹ * (F 0).val 0 z - ↑(cylKerrG33_1D b z)⁻¹ * (F 2).val 0 z,
    (F 1).val 0 z)

def sourceQ {U V : DoubleNullJetData4}
    (H : Wave (unitKerrKappa b) (-unitKerrKappa b) m R S)
    (L : Wave (unitKerrKappa b) (-unitKerrKappa b) m U V) (z : ℝ) (i : Fin 3) : ℂ :=
  (responseQ b hb H i).val 0 z + (responseQ b hb L i).val 0 z

lemma sourceP_zero (H : Wave (unitKerrKappa b) (-2 * unitKerrKappa b) m R S)
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    sourceP b hb H z = 0 ↔
      let w := mkVec4 0 1 z 0
      ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b R w 0 -
        (cylKerrG33_1D b z)⁻¹ * cylF5RHS b R w 2 = 0 ∧ cylF5RHS b R w 1 = 0) ∧
      ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b S w 0 -
        (cylKerrG33_1D b z)⁻¹ * cylF5RHS b S w 2 = 0 ∧ cylF5RHS b S w 1 = 0) := by
  unfold sourceP
  simp only [← (responseP b hb H 0).atCut 0 hz, ← (responseP b hb H 1).atCut 0 hz,
    ← (responseP b hb H 2).atCut 0 hz, normal, Function.iterate_zero_apply, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, Complex.ext_iff, join,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero,
    Complex.zero_re, Complex.zero_im]
  tauto

lemma sourceQ_zero {U V : DoubleNullJetData4}
    (H : Wave (unitKerrKappa b) (-unitKerrKappa b) m R S)
    (L : Wave (unitKerrKappa b) (-unitKerrKappa b) m U V)
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) (i : Fin 3) :
    sourceQ b hb H L z i = 0 ↔
      let w := mkVec4 0 1 z 0
      cylF2RHS b R w i + cylF2RHS b U w i = 0 ∧
      cylF2RHS b S w i + cylF2RHS b V w i = 0 :=
  ((responseQ b hb H i).add (responseQ b hb L i)).zero_iff hz

end TruthMines.SubextremalKerrHorizonGluing.ModeJet
