module

public import TruthMines.Results.VacuumCumulativeContinuation.RiemannData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Actual chart modes of curvature and of its first two derivatives -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

variable {g : Sym2Field4} {U : Set V} {p : V}

def wedge (g : Sym2Field4) (p : V) := entries (field g 0 p)
def wedgeD (g : Sym2Field4) (p : V) (a : Idx) := entries (row (field g 1 p) a)
def wedgeDD (g : Sym2Field4) (p : V) (a b : Idx) :=
  entries (row (row (field g 2 p) a) b)

def modes (g : Sym2Field4) (p : V) := readPair (wedge g p)
def modesD (g : Sym2Field4) (p : V) (a : Idx) := readPair (wedgeD g p a)
def modesDD (g : Sym2Field4) (p : V) (a b : Idx) := readPair (wedgeDD g p a b)

theorem Region.field_sym (h : Region g U) (hp : p ∈ U) : Symmetries (field g 0 p) :=
  ⟨(h.jet_sym hp).skew.view _,(h.jet_sym hp).exch.view _⟩

theorem Region.field_sym_d (h : Region g U) (hp : p ∈ U) (a : Idx) :
    Symmetries (row (field g 1 p) a) :=
  ⟨((h.permutes_cov hp (A := jet g 0) (fun _ hq => (h.jet_sym hq).skew)).view _).row a,
   ((h.permutes_cov hp (A := jet g 0) (fun _ hq => (h.jet_sym hq).exch)).view _).row a⟩

theorem Region.field_sym_dd (h : Region g U) (hp : p ∈ U) (a b : Idx) :
    Symmetries (row (row (field g 2 p) a) b) := by
  have hs := h.permutes_cov hp (A := jet g 1) (fun _ hq =>
    h.permutes_cov hq (A := jet g 0) (fun _ hl => (h.jet_sym hl).skew))
  have he := h.permutes_cov hp (A := jet g 1) (fun _ hq =>
    h.permutes_cov hq (A := jet g 0) (fun _ hl => (h.jet_sym hl).exch))
  exact ⟨((hs.view _).row a).row b,((he.view _).row a).row b⟩

theorem vacuum_table {A : GenTensorVal4 4} (hs : Symmetries A) (ha : Equations eta A) :
    ∃ E B, entries A = expand (pair E B) := by
  refine decompose hs.left hs.pair_eq (fun i j => ?_) ?_
  · have hz : ∑ a, ∑ b, eta a b * entries A a i b j = 0 := ha.div ![i,j]
    simp only [eta,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hz
    norm_num [sign,Fin.sum_univ_four] at hz
    exact hz
  · have hz : entries A 0 3 1 2 + entries A 1 3 2 0 + entries A 2 3 0 1 = 0 :=
      ha.alt ![3,0,1,2]
    rw [hs.pair_eq 0 3,hs.pair_eq 1 3,hs.pair_eq 2 3] at hz
    linarith only [hz]

theorem Region.weyl (h : Region g U) (hp : p ∈ U) :
    ∃ E B, wedge g p = expand (pair E B) :=
  vacuum_table (h.field_sym hp) (h.equations_view hp (h.jet_equations hp))

theorem Region.weyl_d (h : Region g U) (hp : p ∈ U) (a : Idx) :
    ∃ E B, wedgeD g p a = expand (pair E B) :=
  vacuum_table (h.field_sym_d hp a) (h.equations_next hp (A := jet g 0)
    (fun _ hq => h.jet_equations hq) (h.diff_jet hp 0) a)

theorem Region.polarized (h : Region g U) (hp : p ∈ U) :
    ∃ E B, modes g p = blocks E B := by
  obtain ⟨E,B,he⟩ := h.weyl hp
  exact ⟨E,B,by rw [modes,he,read_expand]⟩

theorem Region.polarized_d (h : Region g U) (hp : p ∈ U) (a : Idx) :
    ∃ E B, modesD g p a = blocks E B := by
  obtain ⟨E,B,he⟩ := h.weyl_d hp a
  exact ⟨E,B,by rw [modesD,he,read_expand]⟩

end TruthMines.Results.VacuumCumulativeContinuation
