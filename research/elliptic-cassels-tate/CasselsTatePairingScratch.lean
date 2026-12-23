import CasselsTateChoiceUniquenessScratch
import CasselsTateLeftSumScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTatePairingScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open WeierstrassCurve Affine
open CasselsTateActualValueScratch CasselsTateStageRepresentationScratch
open CasselsTateStageRepresentationScratch.PointStage CasselsTateChoiceUniquenessScratch
open CasselsTateCommonStageRepresentationScratch
open CasselsRationalCircleTorsionScratch CasselsTateCoherentArchLiftScratch
open CasselsTateSameStageRightScratch CasselsTateLeftSumScratch

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

private theorem three_representatives (x y z : pointSha K W) :
    ∃ T : PointStage K, ∃ a b c : T.Cocycles W,
      T.RepOf W x a ∧ T.RepOf W y b ∧ T.RepOf W z c ∧
      T.HasPoints W a ∧ T.HasPoints W b ∧ T.HasPoints W c := by
  obtain ⟨S,a,hx,ha⟩ := exists_sha_stage_rep W x
  obtain ⟨T,b,hy,hb⟩ := exists_sha_stage_rep W y
  obtain ⟨U,c,hz,hc⟩ := exists_sha_stage_rep W z
  obtain ⟨D,hs,ht⟩ := exists_upper_stage S T
  obtain ⟨E,hd,hu⟩ := exists_upper_stage D U
  exact ⟨E,S.enlarge E (hs.trans hd) W a,T.enlarge E (ht.trans hd) W b,U.enlarge E hu W c,
    S.repOf_enlarge E (hs.trans hd) W x a hx,T.repOf_enlarge E (ht.trans hd) W y b hy,
    U.repOf_enlarge E hu W z c hz,S.hasPoints_enlarge E W (hs.trans hd) a ha,
    T.hasPoints_enlarge E W (ht.trans hd) b hb,U.hasPoints_enlarge E W hu c hc⟩

private def value (x y : pointSha K W) : rationalModIntegers :=
  (exists_casselsTate_value W x y).choose

private theorem value_spec (x y : pointSha K W) : IsCasselsTateValue W x y (value W x y) :=
  (exists_casselsTate_value W x y).choose_spec

private theorem value_of_stage (stable : InflationStable W) (C : PointStage K) (x y : pointSha K W)
    (a b : C.Cocycles W) (hx : C.RepOf W x a) (hy : C.RepOf W y b)
    (ha : C.HasPoints W a) (hb : C.HasPoints W b)
    (v : rationalModIntegers) (hv : C.Value W v a b) : value W x y = v :=
  casselsTate_value_unique W stable (value_spec W x y) (C.stageValue_isCasselsTate W x y v a b hx hy ha hb hv)

private theorem right_add_stage (C : PointStage K) (a b c : C.Cocycles W) (ha : C.HasPoints W a)
    (v u s : rationalModIntegers) (hv : C.Value W v a b) (hu : C.Value W u a c)
    (hs : C.Value W s a (C.add W b c)) : s = v+u := by
  obtain ⟨f,t,r,hf,hr,er⟩ := hs
  obtain ⟨f₀,t₀,r₀,hf₀,hr₀,er₀⟩ := hv
  obtain ⟨f₁,t₁,r₁,hf₁,hr₁,er₁⟩ := hu
  exact er.symm.trans ((corrected_right_lineSum_add W.toAffine C.le (coherentArchLift C.le)
    r r₀ r₁ a b c ha f f₀ f₁ t t₀ t₁ hf hf₀ hf₁ hr hr₀ hr₁).trans (congrArg₂ (·+·) er₀ er₁))

private theorem left_add_stage (C : PointStage K) (a b c : C.Cocycles W)
    (ha : C.HasPoints W a) (hc : C.HasPoints W c)
    (v u s : rationalModIntegers) (hv : C.Value W v a b) (hu : C.Value W u c b)
    (hs : C.Value W s (C.add W a c) b) : s = v+u := by
  obtain ⟨f,t,r,hf,hr,er⟩ := hs
  obtain ⟨f₀,t₀,r₀,hf₀,hr₀,er₀⟩ := hv
  obtain ⟨f₁,t₁,r₁,hf₁,hr₁,er₁⟩ := hu
  exact er.symm.trans ((corrected_left_lineSum_add W.toAffine C.le (coherentArchLift C.le)
    r r₀ r₁ a b c ha hc f f₀ f₁ t t₀ t₁ hf hf₀ hf₁ hr hr₀ hr₁).trans (congrArg₂ (·+·) er₀ er₁))

private theorem value_add_right (stable : InflationStable W) (x y z : pointSha K W) :
    value W x (y+z) = value W x y + value W x z := by
  obtain ⟨C,a,b,c,hx,hy,hz,ha,hb,hc⟩ := three_representatives W x y z
  let d := C.add W b c
  let pairs := [(a,b),(a,c),(a,d)]
  have hLoc : ∀ p ∈ pairs, C.HasPoints W p.1 ∧ C.HasPoints W p.2 := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨ha,hb⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨ha,hc⟩
    have e : p = (a,d) := List.mem_singleton.1 hp
    subst p
    exact ⟨ha,C.hasPoints_add W b c hb hc⟩
  obtain ⟨T,h,ev⟩ := C.exists_values_enlarge W stable pairs hLoc
  obtain ⟨v,hv⟩ := ev (a,b) (by simp [pairs])
  obtain ⟨u,hu⟩ := ev (a,c) (by simp [pairs])
  obtain ⟨s,hs⟩ := ev (a,d) (by simp [pairs])
  let A := C.enlarge T h W a
  let B := C.enlarge T h W b
  let C₀ := C.enlarge T h W c
  have hA := C.hasPoints_enlarge T W h a ha
  have hB := C.hasPoints_enlarge T W h b hb
  have hC := C.hasPoints_enlarge T W h c hc
  have rx := C.repOf_enlarge T h W x a hx
  have ry := C.repOf_enlarge T h W y b hy
  have rz := C.repOf_enlarge T h W z c hz
  have hs' : T.Value W s A (T.add W B C₀) := by
    rw [← C.enlarge_add T W h b c]
    exact hs
  have hv₁ := value_of_stage W stable T x y A B rx ry hA hB v hv
  have hu₁ := value_of_stage W stable T x z A C₀ rx rz hA hC u hu
  have hs₁ := value_of_stage W stable T x (y+z) A (T.add W B C₀) rx
    (T.repOf_add W y z B C₀ ry rz) hA (T.hasPoints_add W B C₀ hB hC) s hs'
  exact hs₁.trans ((right_add_stage W T A B C₀ hA v u s hv hu hs').trans
    (congrArg₂ (·+·) hv₁.symm hu₁.symm))

private theorem value_add_left (stable : InflationStable W) (x y z : pointSha K W) :
    value W (x+y) z = value W x z + value W y z := by
  obtain ⟨C,a,b,c,hx,hy,hz,ha,hb,hc⟩ := three_representatives W x y z
  let d := C.add W a b
  let pairs := [(a,c),(b,c),(d,c)]
  have hLoc : ∀ p ∈ pairs, C.HasPoints W p.1 ∧ C.HasPoints W p.2 := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨ha,hc⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨hb,hc⟩
    have e : p = (d,c) := List.mem_singleton.1 hp
    subst p
    exact ⟨C.hasPoints_add W a b ha hb,hc⟩
  obtain ⟨T,h,ev⟩ := C.exists_values_enlarge W stable pairs hLoc
  obtain ⟨v,hv⟩ := ev (a,c) (by simp [pairs])
  obtain ⟨u,hu⟩ := ev (b,c) (by simp [pairs])
  obtain ⟨s,hs⟩ := ev (d,c) (by simp [pairs])
  let A := C.enlarge T h W a
  let B := C.enlarge T h W b
  let C₀ := C.enlarge T h W c
  have hA := C.hasPoints_enlarge T W h a ha
  have hB := C.hasPoints_enlarge T W h b hb
  have hC := C.hasPoints_enlarge T W h c hc
  have rx := C.repOf_enlarge T h W x a hx
  have ry := C.repOf_enlarge T h W y b hy
  have rz := C.repOf_enlarge T h W z c hz
  have hs' : T.Value W s (T.add W A B) C₀ := by
    rw [← C.enlarge_add T W h a b]
    exact hs
  have hv₁ := value_of_stage W stable T x z A C₀ rx rz hA hC v hv
  have hu₁ := value_of_stage W stable T y z B C₀ ry rz hB hC u hu
  have hs₁ := value_of_stage W stable T (x+y) z (T.add W A B) C₀
    (T.repOf_add W x y A B rx ry) rz (T.hasPoints_add W A B hA hB) hC s hs'
  exact hs₁.trans ((left_add_stage W T A C₀ B hA hB v u s hv hu hs').trans
    (congrArg₂ (·+·) hv₁.symm hu₁.symm))

/-- The classical alternating Cassels–Tate pairing on the actual
continuous Tate–Shafarevich group of an elliptic curve. -/
def casselsTate (stable : InflationStable W) : pointSha K W →+ (pointSha K W →+ rationalModIntegers) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (value W x) (value_add_right W stable x))
    (fun x y => AddMonoidHom.ext fun z => value_add_left W stable x y z)

theorem casselsTate_formula (stable : InflationStable W) (x y : pointSha K W) :
    IsCasselsTateValue W x y (casselsTate W stable x y) :=
  value_spec W x y

theorem casselsTate_eq_lineSum (stable : InflationStable W) {x y : pointSha K W} {v : rationalModIntegers}
    (h : IsCasselsTateValue W x y v) : casselsTate W stable x y = v :=
  casselsTate_value_unique W stable (casselsTate_formula W stable x y) h

theorem casselsTate_alternating (stable : InflationStable W) (x : pointSha K W) : casselsTate W stable x x = 0 := by
  obtain ⟨C,a,hx,ha⟩ := exists_sha_stage_rep W x
  exact value_of_stage W stable C x x a a hx hx ha ha 0 (C.diagonal_value_zero W a)

theorem casselsTate_skew (stable : InflationStable W) (x y : pointSha K W) : casselsTate W stable x y = -casselsTate W stable y x := by
  have e₀ := casselsTate_alternating W stable (x+y)
  have e₁ := casselsTate_alternating W stable x
  have e₂ := casselsTate_alternating W stable y
  have h (z : pointSha K W) :
      casselsTate W stable (x+y) z = casselsTate W stable x z + casselsTate W stable y z :=
    congrArg (fun f : pointSha K W →+ rationalModIntegers => f z)
      ((casselsTate W stable).map_add x y)
  rw [h (x+y), (casselsTate W stable x).map_add x y, (casselsTate W stable y).map_add x y,
    e₁,e₂,zero_add,add_zero] at e₀
  exact eq_neg_iff_add_eq_zero.mpr e₀

#print axioms casselsTate_formula
#print axioms casselsTate_eq_lineSum
#print axioms casselsTate_alternating
#print axioms casselsTate_skew

end CasselsTatePairingScratch
