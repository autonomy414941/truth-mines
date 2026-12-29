module

public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD1_0
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD1_1
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD1_2
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD1_3
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD1_4
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD1_5
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD1_6
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD1_7
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_0
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_1
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_2
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_3
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_4
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_5
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_6
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_7
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_8
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_9
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_10
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_11
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_12
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_13
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_14
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_15
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_16
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_17
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_18
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_19
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_20
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_21
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD2_22
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD3_0
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD3_1
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD3_2
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD3_3
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD3_4
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD3_5
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD3_6
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD3_7
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertD3_8

set_option autoImplicit false

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

private theorem mem_cons_elim {α : Type} {P : α → Prop} {a : α} {as : List α}
    (ha : P a) (has : ∀ x ∈ as, P x) : ∀ x ∈ a :: as, P x := by
  intro x hx
  cases hx with
  | head => exact ha
  | tail _ h => exact has x h

private theorem mem_nil_elim {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by
  intro _ hx; cases hx

private theorem mem_append_elim {α : Type} {P : α → Prop} {l1 l2 : List α}
    (h1 : ∀ x ∈ l1, P x) (h2 : ∀ x ∈ l2, P x) : ∀ x ∈ l1 ++ l2, P x := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact h1 x h
  · exact h2 x h

private def d1_0_s0 : List (List D1Work) := [d1_0_w_0, d1_0_w_1, d1_0_w_2, d1_0_w_3, d1_0_w_4, d1_0_w_5, d1_0_w_6, d1_0_w_7, d1_0_w_8, d1_0_w_9, d1_0_w_10, d1_0_w_11, d1_0_w_12, d1_0_w_13, d1_0_w_14, d1_0_w_15, d1_0_w_16, d1_0_w_17, d1_0_w_18, d1_0_w_19]
private theorem d1_0_s0_ok : ∀ ws ∈ d1_0_s0, ∃ es : List Nat, checkD1WorkSlice sixTorusD2MinTree d1Ctx_0 ws es = true := (mem_cons_elim ⟨_, d1_0_thm_0⟩ (mem_cons_elim ⟨_, d1_0_thm_1⟩ (mem_cons_elim ⟨_, d1_0_thm_2⟩ (mem_cons_elim ⟨_, d1_0_thm_3⟩ (mem_cons_elim ⟨_, d1_0_thm_4⟩ (mem_cons_elim ⟨_, d1_0_thm_5⟩ (mem_cons_elim ⟨_, d1_0_thm_6⟩ (mem_cons_elim ⟨_, d1_0_thm_7⟩ (mem_cons_elim ⟨_, d1_0_thm_8⟩ (mem_cons_elim ⟨_, d1_0_thm_9⟩ (mem_cons_elim ⟨_, d1_0_thm_10⟩ (mem_cons_elim ⟨_, d1_0_thm_11⟩ (mem_cons_elim ⟨_, d1_0_thm_12⟩ (mem_cons_elim ⟨_, d1_0_thm_13⟩ (mem_cons_elim ⟨_, d1_0_thm_14⟩ (mem_cons_elim ⟨_, d1_0_thm_15⟩ (mem_cons_elim ⟨_, d1_0_thm_16⟩ (mem_cons_elim ⟨_, d1_0_thm_17⟩ (mem_cons_elim ⟨_, d1_0_thm_18⟩ (mem_cons_elim ⟨_, d1_0_thm_19⟩ mem_nil_elim))))))))))))))))))))
private def d1_0_s1 : List (List D1Work) := [d1_0_w_20, d1_0_w_21, d1_0_w_22, d1_0_w_23, d1_0_w_24, d1_0_w_25, d1_0_w_26, d1_0_w_27, d1_0_w_28, d1_0_w_29, d1_0_w_30, d1_0_w_31, d1_0_w_32, d1_0_w_33, d1_0_w_34, d1_0_w_35, d1_0_w_36, d1_0_w_37, d1_0_w_38, d1_0_w_39]
private theorem d1_0_s1_ok : ∀ ws ∈ d1_0_s1, ∃ es : List Nat, checkD1WorkSlice sixTorusD2MinTree d1Ctx_0 ws es = true := (mem_cons_elim ⟨_, d1_0_thm_20⟩ (mem_cons_elim ⟨_, d1_0_thm_21⟩ (mem_cons_elim ⟨_, d1_0_thm_22⟩ (mem_cons_elim ⟨_, d1_0_thm_23⟩ (mem_cons_elim ⟨_, d1_0_thm_24⟩ (mem_cons_elim ⟨_, d1_0_thm_25⟩ (mem_cons_elim ⟨_, d1_0_thm_26⟩ (mem_cons_elim ⟨_, d1_0_thm_27⟩ (mem_cons_elim ⟨_, d1_0_thm_28⟩ (mem_cons_elim ⟨_, d1_0_thm_29⟩ (mem_cons_elim ⟨_, d1_0_thm_30⟩ (mem_cons_elim ⟨_, d1_0_thm_31⟩ (mem_cons_elim ⟨_, d1_0_thm_32⟩ (mem_cons_elim ⟨_, d1_0_thm_33⟩ (mem_cons_elim ⟨_, d1_0_thm_34⟩ (mem_cons_elim ⟨_, d1_0_thm_35⟩ (mem_cons_elim ⟨_, d1_0_thm_36⟩ (mem_cons_elim ⟨_, d1_0_thm_37⟩ (mem_cons_elim ⟨_, d1_0_thm_38⟩ (mem_cons_elim ⟨_, d1_0_thm_39⟩ mem_nil_elim))))))))))))))))))))
private def d1_0_s2 : List (List D1Work) := [d1_0_w_40, d1_0_w_41, d1_0_w_42, d1_0_w_43, d1_0_w_44, d1_0_w_45, d1_0_w_46, d1_0_w_47, d1_0_w_48, d1_0_w_49, d1_0_w_50, d1_0_w_51, d1_0_w_52, d1_0_w_53, d1_0_w_54, d1_0_w_55, d1_0_w_56, d1_0_w_57, d1_0_w_58, d1_0_w_59]
private theorem d1_0_s2_ok : ∀ ws ∈ d1_0_s2, ∃ es : List Nat, checkD1WorkSlice sixTorusD2MinTree d1Ctx_0 ws es = true := (mem_cons_elim ⟨_, d1_0_thm_40⟩ (mem_cons_elim ⟨_, d1_0_thm_41⟩ (mem_cons_elim ⟨_, d1_0_thm_42⟩ (mem_cons_elim ⟨_, d1_0_thm_43⟩ (mem_cons_elim ⟨_, d1_0_thm_44⟩ (mem_cons_elim ⟨_, d1_0_thm_45⟩ (mem_cons_elim ⟨_, d1_0_thm_46⟩ (mem_cons_elim ⟨_, d1_0_thm_47⟩ (mem_cons_elim ⟨_, d1_0_thm_48⟩ (mem_cons_elim ⟨_, d1_0_thm_49⟩ (mem_cons_elim ⟨_, d1_0_thm_50⟩ (mem_cons_elim ⟨_, d1_0_thm_51⟩ (mem_cons_elim ⟨_, d1_0_thm_52⟩ (mem_cons_elim ⟨_, d1_0_thm_53⟩ (mem_cons_elim ⟨_, d1_0_thm_54⟩ (mem_cons_elim ⟨_, d1_0_thm_55⟩ (mem_cons_elim ⟨_, d1_0_thm_56⟩ (mem_cons_elim ⟨_, d1_0_thm_57⟩ (mem_cons_elim ⟨_, d1_0_thm_58⟩ (mem_cons_elim ⟨_, d1_0_thm_59⟩ mem_nil_elim))))))))))))))))))))
private def d1_0_s3 : List (List D1Work) := [d1_0_w_60, d1_0_w_61, d1_0_w_62, d1_0_w_63, d1_0_w_64, d1_0_w_65, d1_0_w_66, d1_0_w_67, d1_0_w_68, d1_0_w_69, d1_0_w_70, d1_0_w_71, d1_0_w_72, d1_0_w_73, d1_0_w_74, d1_0_w_75, d1_0_w_76, d1_0_w_77, d1_0_w_78, d1_0_w_79]
private theorem d1_0_s3_ok : ∀ ws ∈ d1_0_s3, ∃ es : List Nat, checkD1WorkSlice sixTorusD2MinTree d1Ctx_0 ws es = true := (mem_cons_elim ⟨_, d1_0_thm_60⟩ (mem_cons_elim ⟨_, d1_0_thm_61⟩ (mem_cons_elim ⟨_, d1_0_thm_62⟩ (mem_cons_elim ⟨_, d1_0_thm_63⟩ (mem_cons_elim ⟨_, d1_0_thm_64⟩ (mem_cons_elim ⟨_, d1_0_thm_65⟩ (mem_cons_elim ⟨_, d1_0_thm_66⟩ (mem_cons_elim ⟨_, d1_0_thm_67⟩ (mem_cons_elim ⟨_, d1_0_thm_68⟩ (mem_cons_elim ⟨_, d1_0_thm_69⟩ (mem_cons_elim ⟨_, d1_0_thm_70⟩ (mem_cons_elim ⟨_, d1_0_thm_71⟩ (mem_cons_elim ⟨_, d1_0_thm_72⟩ (mem_cons_elim ⟨_, d1_0_thm_73⟩ (mem_cons_elim ⟨_, d1_0_thm_74⟩ (mem_cons_elim ⟨_, d1_0_thm_75⟩ (mem_cons_elim ⟨_, d1_0_thm_76⟩ (mem_cons_elim ⟨_, d1_0_thm_77⟩ (mem_cons_elim ⟨_, d1_0_thm_78⟩ (mem_cons_elim ⟨_, d1_0_thm_79⟩ mem_nil_elim))))))))))))))))))))
private def d1_0_s4 : List (List D1Work) := [d1_0_w_80, d1_0_w_81, d1_0_w_82, d1_0_w_83, d1_0_w_84, d1_0_w_85, d1_0_w_86, d1_0_w_87, d1_0_w_88, d1_0_w_89, d1_0_w_90, d1_0_w_91, d1_0_w_92, d1_0_w_93, d1_0_w_94, d1_0_w_95, d1_0_w_96, d1_0_w_97, d1_0_w_98, d1_0_w_99]
private theorem d1_0_s4_ok : ∀ ws ∈ d1_0_s4, ∃ es : List Nat, checkD1WorkSlice sixTorusD2MinTree d1Ctx_0 ws es = true := (mem_cons_elim ⟨_, d1_0_thm_80⟩ (mem_cons_elim ⟨_, d1_0_thm_81⟩ (mem_cons_elim ⟨_, d1_0_thm_82⟩ (mem_cons_elim ⟨_, d1_0_thm_83⟩ (mem_cons_elim ⟨_, d1_0_thm_84⟩ (mem_cons_elim ⟨_, d1_0_thm_85⟩ (mem_cons_elim ⟨_, d1_0_thm_86⟩ (mem_cons_elim ⟨_, d1_0_thm_87⟩ (mem_cons_elim ⟨_, d1_0_thm_88⟩ (mem_cons_elim ⟨_, d1_0_thm_89⟩ (mem_cons_elim ⟨_, d1_0_thm_90⟩ (mem_cons_elim ⟨_, d1_0_thm_91⟩ (mem_cons_elim ⟨_, d1_0_thm_92⟩ (mem_cons_elim ⟨_, d1_0_thm_93⟩ (mem_cons_elim ⟨_, d1_0_thm_94⟩ (mem_cons_elim ⟨_, d1_0_thm_95⟩ (mem_cons_elim ⟨_, d1_0_thm_96⟩ (mem_cons_elim ⟨_, d1_0_thm_97⟩ (mem_cons_elim ⟨_, d1_0_thm_98⟩ (mem_cons_elim ⟨_, d1_0_thm_99⟩ mem_nil_elim))))))))))))))))))))
private def d1_0_s5 : List (List D1Work) := [d1_0_w_100, d1_0_w_101, d1_0_w_102, d1_0_w_103, d1_0_w_104, d1_0_w_105, d1_0_w_106, d1_0_w_107, d1_0_w_108, d1_0_w_109, d1_0_w_110, d1_0_w_111, d1_0_w_112, d1_0_w_113, d1_0_w_114, d1_0_w_115, d1_0_w_116, d1_0_w_117, d1_0_w_118, d1_0_w_119]
private theorem d1_0_s5_ok : ∀ ws ∈ d1_0_s5, ∃ es : List Nat, checkD1WorkSlice sixTorusD2MinTree d1Ctx_0 ws es = true := (mem_cons_elim ⟨_, d1_0_thm_100⟩ (mem_cons_elim ⟨_, d1_0_thm_101⟩ (mem_cons_elim ⟨_, d1_0_thm_102⟩ (mem_cons_elim ⟨_, d1_0_thm_103⟩ (mem_cons_elim ⟨_, d1_0_thm_104⟩ (mem_cons_elim ⟨_, d1_0_thm_105⟩ (mem_cons_elim ⟨_, d1_0_thm_106⟩ (mem_cons_elim ⟨_, d1_0_thm_107⟩ (mem_cons_elim ⟨_, d1_0_thm_108⟩ (mem_cons_elim ⟨_, d1_0_thm_109⟩ (mem_cons_elim ⟨_, d1_0_thm_110⟩ (mem_cons_elim ⟨_, d1_0_thm_111⟩ (mem_cons_elim ⟨_, d1_0_thm_112⟩ (mem_cons_elim ⟨_, d1_0_thm_113⟩ (mem_cons_elim ⟨_, d1_0_thm_114⟩ (mem_cons_elim ⟨_, d1_0_thm_115⟩ (mem_cons_elim ⟨_, d1_0_thm_116⟩ (mem_cons_elim ⟨_, d1_0_thm_117⟩ (mem_cons_elim ⟨_, d1_0_thm_118⟩ (mem_cons_elim ⟨_, d1_0_thm_119⟩ mem_nil_elim))))))))))))))))))))
private def d1_0_s6 : List (List D1Work) := [d1_0_w_120, d1_0_w_121, d1_0_w_122, d1_0_w_123, d1_0_w_124, d1_0_w_125, d1_0_w_126, d1_0_w_127, d1_0_w_128, d1_0_w_129, d1_0_w_130, d1_0_w_131, d1_0_w_132, d1_0_w_133, d1_0_w_134, d1_0_w_135, d1_0_w_136, d1_0_w_137, d1_0_w_138, d1_0_w_139]
private theorem d1_0_s6_ok : ∀ ws ∈ d1_0_s6, ∃ es : List Nat, checkD1WorkSlice sixTorusD2MinTree d1Ctx_0 ws es = true := (mem_cons_elim ⟨_, d1_0_thm_120⟩ (mem_cons_elim ⟨_, d1_0_thm_121⟩ (mem_cons_elim ⟨_, d1_0_thm_122⟩ (mem_cons_elim ⟨_, d1_0_thm_123⟩ (mem_cons_elim ⟨_, d1_0_thm_124⟩ (mem_cons_elim ⟨_, d1_0_thm_125⟩ (mem_cons_elim ⟨_, d1_0_thm_126⟩ (mem_cons_elim ⟨_, d1_0_thm_127⟩ (mem_cons_elim ⟨_, d1_0_thm_128⟩ (mem_cons_elim ⟨_, d1_0_thm_129⟩ (mem_cons_elim ⟨_, d1_0_thm_130⟩ (mem_cons_elim ⟨_, d1_0_thm_131⟩ (mem_cons_elim ⟨_, d1_0_thm_132⟩ (mem_cons_elim ⟨_, d1_0_thm_133⟩ (mem_cons_elim ⟨_, d1_0_thm_134⟩ (mem_cons_elim ⟨_, d1_0_thm_135⟩ (mem_cons_elim ⟨_, d1_0_thm_136⟩ (mem_cons_elim ⟨_, d1_0_thm_137⟩ (mem_cons_elim ⟨_, d1_0_thm_138⟩ (mem_cons_elim ⟨_, d1_0_thm_139⟩ mem_nil_elim))))))))))))))))))))
private def d1_0_s7 : List (List D1Work) := [d1_0_w_140, d1_0_w_141, d1_0_w_142, d1_0_w_143, d1_0_w_144, d1_0_w_145, d1_0_w_146, d1_0_w_147, d1_0_w_148, d1_0_w_149, d1_0_w_150, d1_0_w_151, d1_0_w_152, d1_0_w_153, d1_0_w_154, d1_0_w_155, d1_0_w_156, d1_0_w_157, d1_0_w_158, d1_0_w_159]
private theorem d1_0_s7_ok : ∀ ws ∈ d1_0_s7, ∃ es : List Nat, checkD1WorkSlice sixTorusD2MinTree d1Ctx_0 ws es = true := (mem_cons_elim ⟨_, d1_0_thm_140⟩ (mem_cons_elim ⟨_, d1_0_thm_141⟩ (mem_cons_elim ⟨_, d1_0_thm_142⟩ (mem_cons_elim ⟨_, d1_0_thm_143⟩ (mem_cons_elim ⟨_, d1_0_thm_144⟩ (mem_cons_elim ⟨_, d1_0_thm_145⟩ (mem_cons_elim ⟨_, d1_0_thm_146⟩ (mem_cons_elim ⟨_, d1_0_thm_147⟩ (mem_cons_elim ⟨_, d1_0_thm_148⟩ (mem_cons_elim ⟨_, d1_0_thm_149⟩ (mem_cons_elim ⟨_, d1_0_thm_150⟩ (mem_cons_elim ⟨_, d1_0_thm_151⟩ (mem_cons_elim ⟨_, d1_0_thm_152⟩ (mem_cons_elim ⟨_, d1_0_thm_153⟩ (mem_cons_elim ⟨_, d1_0_thm_154⟩ (mem_cons_elim ⟨_, d1_0_thm_155⟩ (mem_cons_elim ⟨_, d1_0_thm_156⟩ (mem_cons_elim ⟨_, d1_0_thm_157⟩ (mem_cons_elim ⟨_, d1_0_thm_158⟩ (mem_cons_elim ⟨_, d1_0_thm_159⟩ mem_nil_elim))))))))))))))))))))
private def d1_0_s8 : List (List D1Work) := [d1_0_w_160, d1_0_w_161, d1_0_w_162, d1_0_w_163, d1_0_w_164, d1_0_w_165, d1_0_w_166, d1_0_w_167, d1_0_w_168, d1_0_w_169, d1_0_w_170, d1_0_w_171, d1_0_w_172, d1_0_w_173]
private theorem d1_0_s8_ok : ∀ ws ∈ d1_0_s8, ∃ es : List Nat, checkD1WorkSlice sixTorusD2MinTree d1Ctx_0 ws es = true := (mem_cons_elim ⟨_, d1_0_thm_160⟩ (mem_cons_elim ⟨_, d1_0_thm_161⟩ (mem_cons_elim ⟨_, d1_0_thm_162⟩ (mem_cons_elim ⟨_, d1_0_thm_163⟩ (mem_cons_elim ⟨_, d1_0_thm_164⟩ (mem_cons_elim ⟨_, d1_0_thm_165⟩ (mem_cons_elim ⟨_, d1_0_thm_166⟩ (mem_cons_elim ⟨_, d1_0_thm_167⟩ (mem_cons_elim ⟨_, d1_0_thm_168⟩ (mem_cons_elim ⟨_, d1_0_thm_169⟩ (mem_cons_elim ⟨_, d1_0_thm_170⟩ (mem_cons_elim ⟨_, d1_0_thm_171⟩ (mem_cons_elim ⟨_, d1_0_thm_172⟩ (mem_cons_elim ⟨_, d1_0_thm_173⟩ mem_nil_elim))))))))))))))
private def d1_0_slices : List (List D1Work) := (d1_0_s0 ++ (d1_0_s1 ++ (d1_0_s2 ++ (d1_0_s3 ++ (d1_0_s4 ++ (d1_0_s5 ++ (d1_0_s6 ++ (d1_0_s7 ++ d1_0_s8))))))))
private theorem d1_0_meta : checkD1NodeMeta (sixTorusD1Tree.getD 0 dfltNodeD1) d1Balls_0 d1SOS_0 d1Ctx_0 d1_0_slices.flatten = true := by
  decide +kernel
theorem nodeD1_verified_0 : NodeD1Verified sixTorusD2MinTree (sixTorusD1Tree.getD 0 dfltNodeD1) :=
  ⟨d1Balls_0, d1SOS_0, d1Ctx_0, d1_0_slices, d1_0_meta, (mem_append_elim d1_0_s0_ok (mem_append_elim d1_0_s1_ok (mem_append_elim d1_0_s2_ok (mem_append_elim d1_0_s3_ok (mem_append_elim d1_0_s4_ok (mem_append_elim d1_0_s5_ok (mem_append_elim d1_0_s6_ok (mem_append_elim d1_0_s7_ok d1_0_s8_ok))))))))⟩

private def d2_4_s0 : List (List (Nat × Nat × Nat × Nat)) := [d2_4_w_0, d2_4_w_1, d2_4_w_2, d2_4_w_3, d2_4_w_4, d2_4_w_5, d2_4_w_6, d2_4_w_7, d2_4_w_8, d2_4_w_9, d2_4_w_10, d2_4_w_11, d2_4_w_12, d2_4_w_13, d2_4_w_14, d2_4_w_15, d2_4_w_16, d2_4_w_17, d2_4_w_18, d2_4_w_19]
private theorem d2_4_s0_ok : ∀ ws ∈ d2_4_s0, ∃ subs es, checkD2LinesSlice sixTorusD3MinTree (sixTorusD2Tree.getD 4 dfltNodeD2).adj d2Ctx_4 ws subs es = true := (mem_cons_elim ⟨_, _, d2_4_thm_0⟩ (mem_cons_elim ⟨_, _, d2_4_thm_1⟩ (mem_cons_elim ⟨_, _, d2_4_thm_2⟩ (mem_cons_elim ⟨_, _, d2_4_thm_3⟩ (mem_cons_elim ⟨_, _, d2_4_thm_4⟩ (mem_cons_elim ⟨_, _, d2_4_thm_5⟩ (mem_cons_elim ⟨_, _, d2_4_thm_6⟩ (mem_cons_elim ⟨_, _, d2_4_thm_7⟩ (mem_cons_elim ⟨_, _, d2_4_thm_8⟩ (mem_cons_elim ⟨_, _, d2_4_thm_9⟩ (mem_cons_elim ⟨_, _, d2_4_thm_10⟩ (mem_cons_elim ⟨_, _, d2_4_thm_11⟩ (mem_cons_elim ⟨_, _, d2_4_thm_12⟩ (mem_cons_elim ⟨_, _, d2_4_thm_13⟩ (mem_cons_elim ⟨_, _, d2_4_thm_14⟩ (mem_cons_elim ⟨_, _, d2_4_thm_15⟩ (mem_cons_elim ⟨_, _, d2_4_thm_16⟩ (mem_cons_elim ⟨_, _, d2_4_thm_17⟩ (mem_cons_elim ⟨_, _, d2_4_thm_18⟩ (mem_cons_elim ⟨_, _, d2_4_thm_19⟩ mem_nil_elim))))))))))))))))))))
private def d2_4_s1 : List (List (Nat × Nat × Nat × Nat)) := [d2_4_w_20, d2_4_w_21, d2_4_w_22, d2_4_w_23, d2_4_w_24, d2_4_w_25, d2_4_w_26, d2_4_w_27, d2_4_w_28, d2_4_w_29, d2_4_w_30, d2_4_w_31, d2_4_w_32, d2_4_w_33, d2_4_w_34, d2_4_w_35, d2_4_w_36, d2_4_w_37, d2_4_w_38, d2_4_w_39]
private theorem d2_4_s1_ok : ∀ ws ∈ d2_4_s1, ∃ subs es, checkD2LinesSlice sixTorusD3MinTree (sixTorusD2Tree.getD 4 dfltNodeD2).adj d2Ctx_4 ws subs es = true := (mem_cons_elim ⟨_, _, d2_4_thm_20⟩ (mem_cons_elim ⟨_, _, d2_4_thm_21⟩ (mem_cons_elim ⟨_, _, d2_4_thm_22⟩ (mem_cons_elim ⟨_, _, d2_4_thm_23⟩ (mem_cons_elim ⟨_, _, d2_4_thm_24⟩ (mem_cons_elim ⟨_, _, d2_4_thm_25⟩ (mem_cons_elim ⟨_, _, d2_4_thm_26⟩ (mem_cons_elim ⟨_, _, d2_4_thm_27⟩ (mem_cons_elim ⟨_, _, d2_4_thm_28⟩ (mem_cons_elim ⟨_, _, d2_4_thm_29⟩ (mem_cons_elim ⟨_, _, d2_4_thm_30⟩ (mem_cons_elim ⟨_, _, d2_4_thm_31⟩ (mem_cons_elim ⟨_, _, d2_4_thm_32⟩ (mem_cons_elim ⟨_, _, d2_4_thm_33⟩ (mem_cons_elim ⟨_, _, d2_4_thm_34⟩ (mem_cons_elim ⟨_, _, d2_4_thm_35⟩ (mem_cons_elim ⟨_, _, d2_4_thm_36⟩ (mem_cons_elim ⟨_, _, d2_4_thm_37⟩ (mem_cons_elim ⟨_, _, d2_4_thm_38⟩ (mem_cons_elim ⟨_, _, d2_4_thm_39⟩ mem_nil_elim))))))))))))))))))))
private def d2_4_s2 : List (List (Nat × Nat × Nat × Nat)) := [d2_4_w_40, d2_4_w_41, d2_4_w_42, d2_4_w_43, d2_4_w_44, d2_4_w_45, d2_4_w_46, d2_4_w_47, d2_4_w_48, d2_4_w_49, d2_4_w_50, d2_4_w_51, d2_4_w_52, d2_4_w_53, d2_4_w_54, d2_4_w_55, d2_4_w_56, d2_4_w_57, d2_4_w_58, d2_4_w_59]
private theorem d2_4_s2_ok : ∀ ws ∈ d2_4_s2, ∃ subs es, checkD2LinesSlice sixTorusD3MinTree (sixTorusD2Tree.getD 4 dfltNodeD2).adj d2Ctx_4 ws subs es = true := (mem_cons_elim ⟨_, _, d2_4_thm_40⟩ (mem_cons_elim ⟨_, _, d2_4_thm_41⟩ (mem_cons_elim ⟨_, _, d2_4_thm_42⟩ (mem_cons_elim ⟨_, _, d2_4_thm_43⟩ (mem_cons_elim ⟨_, _, d2_4_thm_44⟩ (mem_cons_elim ⟨_, _, d2_4_thm_45⟩ (mem_cons_elim ⟨_, _, d2_4_thm_46⟩ (mem_cons_elim ⟨_, _, d2_4_thm_47⟩ (mem_cons_elim ⟨_, _, d2_4_thm_48⟩ (mem_cons_elim ⟨_, _, d2_4_thm_49⟩ (mem_cons_elim ⟨_, _, d2_4_thm_50⟩ (mem_cons_elim ⟨_, _, d2_4_thm_51⟩ (mem_cons_elim ⟨_, _, d2_4_thm_52⟩ (mem_cons_elim ⟨_, _, d2_4_thm_53⟩ (mem_cons_elim ⟨_, _, d2_4_thm_54⟩ (mem_cons_elim ⟨_, _, d2_4_thm_55⟩ (mem_cons_elim ⟨_, _, d2_4_thm_56⟩ (mem_cons_elim ⟨_, _, d2_4_thm_57⟩ (mem_cons_elim ⟨_, _, d2_4_thm_58⟩ (mem_cons_elim ⟨_, _, d2_4_thm_59⟩ mem_nil_elim))))))))))))))))))))
private def d2_4_s3 : List (List (Nat × Nat × Nat × Nat)) := [d2_4_w_60, d2_4_w_61, d2_4_w_62, d2_4_w_63, d2_4_w_64, d2_4_w_65, d2_4_w_66, d2_4_w_67, d2_4_w_68, d2_4_w_69, d2_4_w_70, d2_4_w_71, d2_4_w_72, d2_4_w_73, d2_4_w_74, d2_4_w_75, d2_4_w_76, d2_4_w_77, d2_4_w_78, d2_4_w_79]
private theorem d2_4_s3_ok : ∀ ws ∈ d2_4_s3, ∃ subs es, checkD2LinesSlice sixTorusD3MinTree (sixTorusD2Tree.getD 4 dfltNodeD2).adj d2Ctx_4 ws subs es = true := (mem_cons_elim ⟨_, _, d2_4_thm_60⟩ (mem_cons_elim ⟨_, _, d2_4_thm_61⟩ (mem_cons_elim ⟨_, _, d2_4_thm_62⟩ (mem_cons_elim ⟨_, _, d2_4_thm_63⟩ (mem_cons_elim ⟨_, _, d2_4_thm_64⟩ (mem_cons_elim ⟨_, _, d2_4_thm_65⟩ (mem_cons_elim ⟨_, _, d2_4_thm_66⟩ (mem_cons_elim ⟨_, _, d2_4_thm_67⟩ (mem_cons_elim ⟨_, _, d2_4_thm_68⟩ (mem_cons_elim ⟨_, _, d2_4_thm_69⟩ (mem_cons_elim ⟨_, _, d2_4_thm_70⟩ (mem_cons_elim ⟨_, _, d2_4_thm_71⟩ (mem_cons_elim ⟨_, _, d2_4_thm_72⟩ (mem_cons_elim ⟨_, _, d2_4_thm_73⟩ (mem_cons_elim ⟨_, _, d2_4_thm_74⟩ (mem_cons_elim ⟨_, _, d2_4_thm_75⟩ (mem_cons_elim ⟨_, _, d2_4_thm_76⟩ (mem_cons_elim ⟨_, _, d2_4_thm_77⟩ (mem_cons_elim ⟨_, _, d2_4_thm_78⟩ (mem_cons_elim ⟨_, _, d2_4_thm_79⟩ mem_nil_elim))))))))))))))))))))
private def d2_4_slices : List (List (Nat × Nat × Nat × Nat)) := (d2_4_s0 ++ (d2_4_s1 ++ (d2_4_s2 ++ d2_4_s3)))
private theorem d2_4_meta : checkD2NodeMeta (sixTorusD2Tree.getD 4 dfltNodeD2) d2Balls_4 d2Ctx_4 d2_4_slices.flatten = true := by
  decide +kernel
theorem nodeD2_verified_4 : NodeD2Verified sixTorusD3MinTree (sixTorusD2Tree.getD 4 dfltNodeD2) :=
  Or.inr ⟨d2Balls_4, d2Ctx_4, d2_4_slices, d2_4_meta, (mem_append_elim d2_4_s0_ok (mem_append_elim d2_4_s1_ok (mem_append_elim d2_4_s2_ok d2_4_s3_ok)))⟩

theorem sixTorus_all_D1_verified (idx : Nat) (hhi : idx < 24) :
    NodeD1Verified sixTorusD2MinTree (sixTorusD1Tree.getD idx dfltNodeD1) := by
  if h0 : idx = 0 then rw [h0]; exact nodeD1_verified_0 else
  if h1 : idx = 1 then rw [h1]; exact nodeD1_verified_1 else
  if h2 : idx = 2 then rw [h2]; exact nodeD1_verified_2 else
  if h3 : idx = 3 then rw [h3]; exact nodeD1_verified_3 else
  if h4 : idx = 4 then rw [h4]; exact nodeD1_verified_4 else
  if h5 : idx = 5 then rw [h5]; exact nodeD1_verified_5 else
  if h6 : idx = 6 then rw [h6]; exact nodeD1_verified_6 else
  if h7 : idx = 7 then rw [h7]; exact nodeD1_verified_7 else
  if h8 : idx = 8 then rw [h8]; exact nodeD1_verified_8 else
  if h9 : idx = 9 then rw [h9]; exact nodeD1_verified_9 else
  if h10 : idx = 10 then rw [h10]; exact nodeD1_verified_10 else
  if h11 : idx = 11 then rw [h11]; exact nodeD1_verified_11 else
  if h12 : idx = 12 then rw [h12]; exact nodeD1_verified_12 else
  if h13 : idx = 13 then rw [h13]; exact nodeD1_verified_13 else
  if h14 : idx = 14 then rw [h14]; exact nodeD1_verified_14 else
  if h15 : idx = 15 then rw [h15]; exact nodeD1_verified_15 else
  if h16 : idx = 16 then rw [h16]; exact nodeD1_verified_16 else
  if h17 : idx = 17 then rw [h17]; exact nodeD1_verified_17 else
  if h18 : idx = 18 then rw [h18]; exact nodeD1_verified_18 else
  if h19 : idx = 19 then rw [h19]; exact nodeD1_verified_19 else
  if h20 : idx = 20 then rw [h20]; exact nodeD1_verified_20 else
  if h21 : idx = 21 then rw [h21]; exact nodeD1_verified_21 else
  if h22 : idx = 22 then rw [h22]; exact nodeD1_verified_22 else
  if h23 : idx = 23 then rw [h23]; exact nodeD1_verified_23 else
  omega

theorem sixTorus_all_D2_verified (idx : Nat) (hhi : idx < 634) :
    NodeD2Verified sixTorusD3MinTree (sixTorusD2Tree.getD idx dfltNodeD2) := by
  if h0 : idx < 4 then exact d2_range_0_4_verified idx (by omega) h0 else
  if h4 : idx = 4 then rw [h4]; exact nodeD2_verified_4 else
  if hb_5 : idx < 20 then exact d2_range_5_20_verified idx (by omega) hb_5 else
  if hb_20 : idx < 35 then exact d2_range_20_35_verified idx (by omega) hb_20 else
  if hb_35 : idx < 46 then exact d2_range_35_46_verified idx (by omega) hb_35 else
  if hb_46 : idx < 62 then exact d2_range_46_62_verified idx (by omega) hb_46 else
  if hb_62 : idx < 99 then exact d2_range_62_99_verified idx (by omega) hb_62 else
  if hb_99 : idx < 115 then exact d2_range_99_115_verified idx (by omega) hb_99 else
  if hb_115 : idx < 125 then exact d2_range_115_125_verified idx (by omega) hb_115 else
  if hb_125 : idx < 135 then exact d2_range_125_135_verified idx (by omega) hb_125 else
  if hb_135 : idx < 156 then exact d2_range_135_156_verified idx (by omega) hb_135 else
  if hb_156 : idx < 194 then exact d2_range_156_194_verified idx (by omega) hb_156 else
  if hb_194 : idx < 237 then exact d2_range_194_237_verified idx (by omega) hb_194 else
  if hb_237 : idx < 290 then exact d2_range_237_290_verified idx (by omega) hb_237 else
  if hb_290 : idx < 344 then exact d2_range_290_344_verified idx (by omega) hb_290 else
  if hb_344 : idx < 404 then exact d2_range_344_404_verified idx (by omega) hb_344 else
  if hb_404 : idx < 468 then exact d2_range_404_468_verified idx (by omega) hb_404 else
  if hb_468 : idx < 504 then exact d2_range_468_504_verified idx (by omega) hb_468 else
  if hb_504 : idx < 531 then exact d2_range_504_531_verified idx (by omega) hb_504 else
  if hb_531 : idx < 589 then exact d2_range_531_589_verified idx (by omega) hb_531 else
  if hb_589 : idx < 634 then exact d2_range_589_634_verified idx (by omega) hb_589 else
  omega

theorem sixTorus_all_D3_verified (idx : Nat) (hhi : idx < 2046) :
    NodeD3Verified (sixTorusD3Tree.getD idx dfltNodeD3) := by
  if hb_0 : idx < 240 then exact d3_range_0_240_verified idx (by omega) hb_0 else
  if hb_240 : idx < 480 then exact d3_range_240_480_verified idx (by omega) hb_240 else
  if hb_480 : idx < 720 then exact d3_range_480_720_verified idx (by omega) hb_480 else
  if hb_720 : idx < 960 then exact d3_range_720_960_verified idx (by omega) hb_720 else
  if hb_960 : idx < 1167 then exact d3_range_960_1167_verified idx (by omega) hb_960 else
  if hb_1167 : idx < 1407 then exact d3_range_1167_1407_verified idx (by omega) hb_1167 else
  if hb_1407 : idx < 1647 then exact d3_range_1407_1647_verified idx (by omega) hb_1407 else
  if hb_1647 : idx < 1887 then exact d3_range_1647_1887_verified idx (by omega) hb_1647 else
  exact d3_range_1887_2046_verified idx (by omega) hhi

end TruthMines.LonelyRunnerCodimensionFour
