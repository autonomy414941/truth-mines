module

public import TruthMines.Results.DeligneEulerSums.RelativeGraph
public import TruthMines.Results.DeligneEulerSums.Kummer
public import TruthMines.Core.NumberTheory.Transcendence.Curves.GM.Galois
import TruthMines.Core.NumberTheory.Arith.Local.CycBridge

/-!
# Logarithm entries in the joint specialization

Read both rows and columns of the length-one path on the multiplicative
group. Its upper right entry gives the translation. Computing the first
column as well ensures the very same specialization has the prescribed
cyclotomic scaling on the Tate period.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence Curves Drive PadicLogarithms
open TruthMines.Core.NumberTheory.Arith.Local (cycQ cycQ_toZModPow)
open MixedTate.Hoffman Arithmetic Matrix

variable {I : Type} (L : LogData Q I)

abbrev LogVertex := Vertex Q (Word Unit 1)

def translate {F : IntermediateField ℚ ℂ} (V : Vertex F (Word Unit 1)) (s : GK F) : ℤ_[2] :=
  ZHat.proj two ((V.gal s).val GM.letter GM.empty)

def logTarget (L : LogData Q I) (V : I → LogVertex) (s : Gamma) (i : I) : ℂ :=
  L.ell i + period * emb (translate (V i) s)

structure LogMatrix {F : IntermediateField ℚ ℂ} (L : LogData F I) (i : I)
    (V : Vertex F (Word Unit 1)) : Prop where
  matrix : V.P = (GM.matrix (L.ell i)).P
  reduction (n : ℕ) [NeZero n] (s : GK F) :
    (GeneralLinearGroup.map (ZHat.mod n) (V.gal s)).val =
      Matrix.reindex GM.wordEquiv GM.wordEquiv
        !![(modCyc n s.val).val, L.kum n s i; 0, 1]

structure Realizes (i : I) (V : LogVertex) : Prop extends LogMatrix L i V where
  primed : Primed V

theorem realize_log [CurveTopo] [Curves.Perfect] [FreeLine] [ProGalois] [CoverReady False]
    (i : I) (hi : L.alpha i ≠ 1) : ∃ V, Realizes L i V := by
  obtain ⟨F, -, -, -, hp, hg⟩ := GM.exists_frame L i (fun h => (hi h).elim)
  exact ⟨F.vertex 1, ⟨hp, hg⟩, primed_cover (Cover.unit (GM.line Q)) F 1⟩

namespace LogMatrix

variable {F : IntermediateField ℚ ℂ} {L : LogData F I} {i : I}
    {V : Vertex F (Word Unit 1)} (h : LogMatrix L i V)

include h

theorem mod_two (s : GK F) (n : ℕ) (u v : Word Unit 1) :
    PadicInt.toZModPow n (ZHat.proj two ((V.gal s).val u v)) =
      !![(modCyc (2^n) s.val).val, L.kum (2^n) s i; 0, 1]
        (GM.wordEquiv.symm u) (GM.wordEquiv.symm v) := by
  erw [← RingHom.comp_apply,
    ZHat.eq_mod (2^n) ((PadicInt.toZModPow n).comp (ZHat.proj two)),
    ← GeneralLinearGroup.map_apply, h.reduction]
  rfl

theorem reduction_translate (s : GK F) (n : ℕ) :
    PadicInt.toZModPow n (translate V s) = L.kum (2^n) s i := by
  have e := h.mod_two s n GM.letter GM.empty
  simp only [GM.wordEquiv_symm_letter, GM.wordEquiv_symm_empty] at e
  exact e

theorem matrix_two (s : GK F) :
    (V.galC two s).val GM.letter GM.letter = emb ((cycQ 2 s.val).val) ∧
    (V.galC two s).val GM.letter GM.empty = emb (translate V s) ∧
    (V.galC two s).val GM.empty GM.letter = 0 ∧
    (V.galC two s).val GM.empty GM.empty = 1 := by
  have hh (u v : Word Unit 1) :
      (V.galC two s).val u v =
        emb (ZHat.proj two ((V.gal s).val u v)) := rfl
  simp only [hh]
  refine ⟨congrArg emb ?_, rfl, ?_, ?_⟩
  · apply PadicInt.ext_of_toZModPow.mp
    intro n
    change _ = PadicInt.toZModPow n (cycQ 2 s.val).val
    rw [h.mod_two, cycQ_toZModPow]
    simp
  · rw [← map_zero emb]
    apply congrArg emb
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    erw [h.mod_two, map_zero]; rfl
  · rw [← map_one emb]
    apply congrArg emb
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    erw [h.mod_two, map_one]; rfl

theorem entries {s : GK F} {G : Graph} (ha : Arrows V s G) :
    G.edge period (emb ((cycQ 2 s.val).val) * period) ∧
    G.edge (L.ell i) (L.ell i + period * emb (translate V s)) := by
  obtain ⟨a,b,c,d⟩ := h.matrix_two s
  have hp := ha GM.letter GM.letter
  have hl := ha GM.letter GM.empty
  simp only [h.matrix, Units.val_mul, Matrix.mul_apply, GM.sumWord,
    GM.matrix_apply, a,b,c,d, GM.wordEquiv_symm_letter, GM.wordEquiv_symm_empty] at hp hl
  constructor
  · rw [mul_comm]
    simpa [period, tatePeriod] using hp
  · rw [add_comm]
    simpa [period, tatePeriod] using hl

end LogMatrix

/-- All the pure coordinate translations can be taken simultaneously
with the same positive integer multiplier, fixing the Tate period. -/
theorem prescribed_translations [Fintype I] (hi : ∀ a : I → ℤ, ∏ i, L.alpha i ^ a i = 1 → a = 0)
    {V : I → LogVertex} (hv : ∀ i, Realizes L i (V i)) :
    ∃ D : ℕ, 0 < D ∧ ∀ b : I → ℕ, ∃ s : Gamma, cyclo s = 1 ∧
      ∀ i, logTarget L V s i = L.ell i + period * (D * (b i:ℂ)) := by
  obtain ⟨D,hd,h⟩ := kummer_tower L hi
  refine ⟨D,hd,fun b => ?_⟩
  obtain ⟨s,hc,hk⟩ := h b
  refine ⟨s,?_,fun i => ?_⟩
  · apply PadicInt.ext_of_toZModPow.mp
    intro n
    change PadicInt.toZModPow n (cycQ 2 s.val).val = _
    rw [cycQ_toZModPow, hc]
    simp
  · have e : translate (V i) s = ((D * b i : ℕ) : ℤ_[2]) := by
      apply PadicInt.ext_of_toZModPow.mp
      intro n
      rw [(hv i).toLogMatrix.reduction_translate, hk, map_natCast]
    rw [logTarget, e, map_natCast, Nat.cast_mul]

theorem log_arrows [Drive.Closure] [Fintype I] [DecidableEq I] [Nonempty I]
    {K : IntermediateField ℚ ℂ} [NumberField K] (hi : Complex.I ∈ K) (d : LoopD.DQual)
    {V : I → LogVertex} (hv : ∀ i, Realizes L i (V i))
    {J : Type} [Fintype J] [DecidableEq J] {W : Vertex Q J}
    (hw : Primed W) (s : Gamma) :
    ∃ G : Graph, Arrows W s G ∧ G.edge period (emb (cyclo s) * period) ∧
      (s = bar → G.Conjugates) ∧ (∀ i, G.edge (L.ell i) (logTarget L V s i)) ∧
      (s.val ∈ GK K → ∀ z : K, G.edge z.val z.val) := by
  obtain ⟨G, hw', hV, hbar, hK⟩ :=
    arrows_relative hi d hw (primed_block (V := V) fun i => (hv i).primed) s
  have h (i) := (hv i).toLogMatrix.entries (arrows_block hV i)
  exact ⟨G,hw',(h (Classical.arbitrary I)).1,hbar,fun i => (h i).2,hK⟩

end TruthMines.Results.DeligneEulerSums
