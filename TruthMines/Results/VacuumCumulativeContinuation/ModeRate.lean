module

public import TruthMines.Results.VacuumCumulativeContinuation.Differential
public import TruthMines.Results.VacuumCumulativeContinuation.ChartPrincipal
public import TruthMines.Results.VacuumCumulativeContinuation.Skew
import Mathlib.Tactic.Ring

/-! # Full frame derivatives including the spectator index -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {a : Idx}

def spinAt (g : Sym2Field4) (p : V) (a : Idx) := block (gamma g p a)
def pushAt (g : Sym2Field4) (p : V) (a : Idx) := boost (gamma g p a)
def changing (g : Sym2Field4) (p : V) (a : Idx) := act (spinAt g p a) (pushAt g p a)

theorem Region.generate' (h : Region g U) (hp : p ∈ U) (a : Idx) :
    gamma g p a = generator (spinAt g p a) (pushAt g p a) :=
  h.generate hp a

theorem Region.field_rate (h : Region g U) (hp : p ∈ U)
    (m : ℕ) (a : Idx) (I : Fin (m+4) → Idx) :
    Rate g p a (fun q => field g m q I)
      (row (field g (m+1) p) a I + slots (gamma g p a) (field g m p) I) :=
  ⟨(h.reg_field m 1 I).contDiffAt (h.domain.mem_nhds hp),
    h.rate hp (jet g m) (h.diff_jet hp m) a I⟩

theorem rate_of_entries {F : V → Entries} {D : Entries}
    (hf : ∀ i j k l, Rate g p a (fun q => F q i j k l) (D i j k l)) :
    PairRate g p a (fun q => readPair (F q)) (readPair D) :=
  ⟨fun _ _ => hf _ _ _ _,fun _ _ => hf _ _ _ _⟩

theorem Region.act_entries (h : Region g U) (hp : p ∈ U) (a : Idx)
    {W : Entries} (hw : ∃ E B, W = expand (pair E B)) :
    readPair (replace (gamma g p a) W) = changing g p a (readPair W) := by
  obtain ⟨E,B,rfl⟩ := hw
  rw [h.generate' hp,read_replace,read_expand]
  rfl

theorem Region.modes_rate (h : Region g U) (hp : p ∈ U) (a : Idx) :
    PairRate g p a (modes g) (modesD g p a + changing g p a (modes g p)) := by
  have hd (i j k l : Idx) :
      Rate g p a (fun q => wedge g q i j k l)
        ((wedgeD g p a + replace (gamma g p a) (wedge g p)) i j k l) := by
    refine (h.field_rate hp 0 a ![i,j,k,l]).congr ?_
    have hs := congrFun (congrFun (congrFun (congrFun
      (slots_entries (gamma g p a) (field g 0 p)) i) j) k) l
    exact congrArg (fun z => wedgeD g p a i j k l + z) hs
  have hf := rate_of_entries (F := wedge g)
    (D := wedgeD g p a + replace (gamma g p a) (wedge g p)) hd
  rw [modesD,modes,← h.act_entries hp a (h.weyl hp)]
  exact hf

theorem read_spectator (C : Axes) (d : Idx) (W : Idx → Entries) :
    readPair (fun i j k l => ∑ b, C d b * W b i j k l) =
      mix C (fun b => readPair (W b)) d := by
  apply Prod.ext <;> funext i j <;> simp [mix,readPair,Fin.sum_univ_four]

theorem Region.modesD_rate (h : Region g U) (hp : p ∈ U) (a d : Idx) :
    PairRate g p a (fun q => modesD g q d)
      ((modesDD g p a d + mix (gamma g p a) (modesD g p) d) +
        changing g p a (modesD g p d)) := by
  let W := wedgeD g p d
  let C := gamma g p a
  let Y : Entries := fun i j k l => ∑ b, C d b * wedgeD g p b i j k l
  let Z := (wedgeDD g p a d + Y) + replace C W
  have hd (i j k l : Idx) : Rate g p a (fun q => wedgeD g q d i j k l) (Z i j k l) := by
    refine (h.field_rate hp 1 a (Fin.cons d ![i,j,k,l])).congr ?_
    rw [slots_cons,← add_assoc]
    have hs := congrFun (congrFun (congrFun (congrFun
      (slots_entries C (row (field g 1 p) d)) i) j) k) l
    exact congrArg (fun z => wedgeDD g p a d i j k l + Y i j k l + z) hs
  have hf := rate_of_entries (F := fun q => wedgeD g q d) (D := Z) hd
  have hy : readPair Y = mix C (modesD g p) d := read_spectator C d (wedgeD g p)
  have hw : readPair (replace C W) = changing g p a (modesD g p d) :=
    h.act_entries hp a (h.weyl_d hp d)
  rw [← hw,← hy]
  exact hf

end TruthMines.Results.VacuumCumulativeContinuation
