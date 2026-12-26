/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.VectorStep
public import TruthMines.Results.TripleProductFiberObstruction.UnitsCoordinates
public import TruthMines.Results.TripleProductFiberObstruction.ChartMatrices

/-!
# Passage of the first fiber operation through the Whittaker integral

The two right actions are transitive on the lifted base. Intertwine
the resulting common operator with a genuine vector-valued Haar
integral. Its closed graph on the whole L² space then controls the
limits of arbitrary compact packets.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix MeasureTheory Topology

variable {U : Type} [MeasurableSpace U] {ν : Measure U} {μ : Measure Label} {D : InducingData}

private lemma continuous_density (c : Channel) (F : Lifted D ν c.L) (p : Label) :
    Continuous (fun a : Lift × Units₀ => density c F p a.1 a.2) := by
  have ht := (continuous_point c.m).comp
    (continuous_snd (X := Lift) (Y := Units₀))
  have hd : Continuous (fun a : Lift × Units₀ => (GeneralLinearGroup.det a.1.2 : K)) :=
    (Units.continuous_val.comp (continuous_snd.comp continuous_fst)).matrix_det
  have hg : Continuous (fun a : Lift × Units₀ => argument a.1.2 (point c.m a.2) * a.1.1) :=
    (argument_continuous.comp ((continuous_snd.comp continuous_fst).prodMk ht)).mul
      (continuous_fst.comp continuous_fst)
  unfold density
  dsimp only
  refine Continuous.div ((((continuous_char c.χ.char).comp continuous_snd).mul
    (F.A.val.continuous.comp (continuous_const.prodMk hg))).mul
      (F.B.val.continuous.comp (continuous_const.prodMk (continuous_snd.comp continuous_fst))))
    (Complex.continuous_ofReal.comp ((Units.continuous_val.comp ht).norm.mul hd.norm.sqrt)) ?_
  exact fun a => Complex.ofReal_ne_zero.mpr (mul_ne_zero (norm_ne_zero_iff.mpr (Units.ne_zero _))
    (Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr (Units.ne_zero _))))

@[expose] public def baseOp (b : BundleMap ν) := b.act 1 ((1 : G 2).val.row 1)

private lemma at_base (b : BundleMap ν) (z : Lift) :
    b.act z.1 (z.2.val.row 1) = baseOp b := by
  simpa only [one_mul,baseOp] using b.equivariant 1 1 z.1 z.2

public lemma transform_packet (c : Channel) (F : Lifted D ν c.L) (p : Label)
    (b : BundleMap ν) :
    packet c F p (fun z => b.act z.1 (z.2.val.row 1) (F.test z)) =
      baseOp b (packet c F p F.test) := by
  let _ : SecondCountableTopology Units₀ := IsEmbedding.subtypeVal.secondCountableTopology
  have hi : IntegrableOn (fun a : Lift × Units₀ => density c F p a.1 a.2 • F.test a.1)
      (F.V ×ˢ Set.univ) (Measure.haar.prod unitMass) :=
    ContinuousOn.integrableOn_compact (F.compact.prod isCompact_univ)
      ((continuous_density c F p).smul (F.test.continuous.comp continuous_fst)).continuousOn
  unfold packet
  rw [← (baseOp b).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with a
  rw [at_base,map_smul]

private lemma in_graph (c : Channel) (b : BundleMap ν) {a d : Sections μ ν}
    (h : (a,d) ∈ (Submodule.span ℂ (graph D b c μ)).topologicalClosure) :
    d = (baseOp b).compLp a := by
  let X := Sections μ ν
  let T := (ContinuousLinearMap.snd ℂ X X) -
    ((baseOp b).compLpL 2 μ).comp (ContinuousLinearMap.fst ℂ X X)
  have hs : Submodule.span ℂ (graph D b c μ) ≤ LinearMap.ker T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro ⟨x,y⟩ ⟨F,hF⟩
    change y - (baseOp b).compLp x = 0
    apply sub_eq_zero.mpr
    apply Lp.ext
    filter_upwards [hF,(baseOp b).coeFn_compLp x] with p hp hx
    exact hp.2.trans ((transform_packet c F p b).trans
      ((congrArg (baseOp b) hp.1).symm.trans hx.symm))
  exact sub_eq_zero.mp (Submodule.topologicalClosure_minimal _ hs T.isClosed_ker h)

public lemma vector_action {v w : Table μ ν} (h : VectorStep D v w) :
    ∃ B : Multiplicity ν →L[ℂ] Multiplicity ν, ∀ c, ∀ᵐ p ∂μ, w c p = B (v c p) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨baseOp b,fun c => ?_⟩
  rw [in_graph c b (hb c)]
  exact (baseOp b).coeFn_compLp _

end TruthMines.Results.TripleProductFiberObstruction.Chart
