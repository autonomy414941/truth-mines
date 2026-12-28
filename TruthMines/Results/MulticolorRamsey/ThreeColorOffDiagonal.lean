module

public import TruthMines.Results.MulticolorRamsey.ThreeColorStarProfiles


/-!
# Off-diagonal three-color Ramsey certificates

Each bound uses the hypotheses in `ThreeColorCliqueHypotheses`. For each certificate,
Lean checks the sub-bound indices and clique masks, the mixed star inequalities,
positivity of every symmetrized orbit score and coverage of the labeled patterns.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.MulticolorRamsey

open StarProfiles

/-- The two- and three-color inputs used in the chain to the six-clique diagonal. -/
structure ThreeColorCliqueHypotheses : Prop where
  twoColor3_6 : RamseyUpperBound ![3, 6] 18
  twoColor4_5 : RamseyUpperBound ![4, 5] 25
  twoColor4_6 : RamseyUpperBound ![4, 6] 40
  twoColor5_5 : RamseyUpperBound ![5, 5] 46
  twoColor6_6 : RamseyUpperBound ![6, 6] 160
  threeColor3_3_5 : RamseyUpperBound ![3, 3, 5] 57
  threeColor3_3_6 : RamseyUpperBound ![3, 3, 6] 86
  threeColor3_4_4 : RamseyUpperBound ![3, 4, 4] 73
  threeColor3_4_5 : RamseyUpperBound ![3, 4, 5] 137
  threeColor3_4_6 : RamseyUpperBound ![3, 4, 6] 245
  threeColor3_5_5 : RamseyUpperBound ![3, 5, 5] 316
  threeColor3_5_6 : RamseyUpperBound ![3, 5, 6] 619
  threeColor4_4_4 : RamseyUpperBound ![4, 4, 4] 198

theorem FrontierRamseyHypotheses.threeColorInputs (h : FrontierRamseyHypotheses) :
    ThreeColorCliqueHypotheses :=
  ⟨h.twoColor3_6, h.twoColor4_5, h.twoColor4_6, h.twoColor5_5,
   h.twoColor6_6, h.threeColor3_3_5, h.threeColor3_3_6,
   h.threeColor3_4_4, h.threeColor3_4_5, h.threeColor3_4_6,
   h.threeColor3_5_5, h.threeColor3_5_6, h.threeColor4_4_4⟩

/-- The cap 471 follows already from 137 and 198. -/
theorem ThreeColorCliqueHypotheses.threeColor4_4_5 (h : ThreeColorCliqueHypotheses) :
    RamseyUpperBound ![4, 4, 5] 471 := by
  refine ramseyUpperBound_recurrence (by decide : 1 ≤ 3) (t := ![4, 4, 5])
    (B := ![137, 137, 198]) ?_ (by decide)
  intro i
  fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
      h.threeColor3_4_5
  · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
      h.threeColor3_4_5
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
      h.threeColor4_4_4

/-- Recover the two-color cap for the mixed neighborhoods from the two-color inputs. -/
theorem ramsey_5_6_mixed (h : ThreeColorCliqueHypotheses) :
    RamseyUpperBound ![5, 6] 85 := by
  refine ramseyUpperBound_parity_recurrence (t := ![5, 6]) (B := ![40, 46])
    ?_ (by decide) 0 (by decide) (by decide)
  intro i
  fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1] (by decide) h.twoColor4_6
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1] (by decide) h.twoColor5_5

namespace Ramsey4_5_5

private def subs : Fin 9 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 4, 5], 25)
  | ⟨1, _⟩ => (![2, 5, 5], 46)
  | ⟨2, _⟩ => (![3, 3, 5], 57)
  | ⟨3, _⟩ => (![3, 4, 4], 73)
  | ⟨4, _⟩ => (![3, 4, 5], 137)
  | ⟨5, _⟩ => (![3, 5, 4], 137)
  | ⟨6, _⟩ => (![4, 3, 5], 137)
  | ⟨7, _⟩ => (![4, 4, 4], 198)
  | ⟨8, _⟩ => (![4, 5, 3], 137)

private def positive : Weights :=
  ⟨⟨⟨11939841620166, 0, 0, 0⟩, ⟨0, 282763804201, 867023805036, 0⟩, ⟨0, 867023805036, 282763804201, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 282763804201, 867023805036, 0⟩, ⟨282763804201, 225928828663, 0, 0⟩, ⟨867023805036, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 867023805036, 282763804201, 0⟩, ⟨867023805036, 0, 0, 0⟩, ⟨282763804201, 0, 225928828663, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def negative : Weights :=
  ⟨⟨⟨0, 2795505955075, 2795505955075, 0⟩, ⟨2795505955075, 0, 0, 0⟩, ⟨2795505955075, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨2795505955075, 0, 0, 0⟩, ⟨0, 0, 193301110216, 0⟩, ⟨0, 193301110216, 193301110216, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨2795505955075, 0, 0, 0⟩, ⟨0, 193301110216, 193301110216, 0⟩, ⟨0, 193301110216, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def caps : Quad (Quad (Quad (List CapNat))) :=
  ⟨⟨⟨[⟨16983449851, some 0, some 0, none, 44, 1, ⟨3, 0, 0, 0⟩⟩], [⟨2263656024, some 0, some 0, some 1, 24, 0, ⟨3, 4, 0, 0⟩⟩,
        ⟨44128774204, none, some 1, some 1, 136, 6, ⟨0, 6, 0, 0⟩⟩], [], []⟩,
     ⟨[], [⟨16585324330, some 0, some 0, none, 45, 1, ⟨3, 0, 0, 0⟩⟩,
        ⟨48, some 0, some 0, some 1, 24, 0, ⟨3, 4, 0, 0⟩⟩], [⟨18759131370, some 0, none, some 1, 136, 4, ⟨1, 4, 0, 0⟩⟩,
        ⟨20075737101, some 0, some 1, none, 136, 4, ⟨1, 2, 0, 0⟩⟩,
        ⟨3732073117, none, some 1, some 2, 197, 7, ⟨0, 2, 4, 0⟩⟩,
        ⟨905462352, some 0, some 1, some 2, 72, 3, ⟨1, 2, 4, 0⟩⟩,
        ⟨5002451655, none, some 2, some 0, 136, 5, ⟨4, 0, 2, 0⟩⟩,
        ⟨8278460471, some 0, some 2, none, 136, 5, ⟨1, 0, 2, 0⟩⟩,
        ⟨8233387042, none, some 2, some 1, 197, 7, ⟨0, 4, 2, 0⟩⟩,
        ⟨905462409, some 0, some 2, some 1, 72, 3, ⟨1, 4, 2, 0⟩⟩,
        ⟨452731205, some 2, some 1, some 0, 72, 3, ⟨4, 2, 1, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [⟨905462381, some 0, some 1, some 1, 56, 2, ⟨1, 6, 0, 0⟩⟩], [⟨321, some 0, none, some 1, 136, 4, ⟨1, 4, 0, 0⟩⟩,
        ⟨9700233208, none, some 2, some 2, 136, 8, ⟨0, 0, 6, 0⟩⟩,
        ⟨28, some 1, some 0, some 2, 72, 3, ⟨2, 1, 4, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩⟩

private def squares : Quad (List SqNat) :=
  ⟨[square 0 4 (-4) 4 (-18) 0 (-4) 0 18,
     square 0 4503 (-4503) (-4503) 0 29398 4503 (-29398) 0,
     square 0 61680 (-61680) (-61680) 0 (-18895) 61680 18895 0,
     square 0 (-61844) 61844 (-61844) (-25955) 0 61844 0 25955,
     square (-160177) (-8601) (-8601) (-8601) 21241 10603 (-8601) 10603 21241,
     square 0 (-83729) (-83729) 83729 0 0 83729 0 0],
    [square (-4) (-4) 7 (-4) (-15) (-2) 7 (-2) 16,
     square 0 8178 28537 (-8178) 0 16993 (-28537) (-16993) 0,
     square 14020 17629 27403 17629 17564 (-33720) 27403 (-33720) (-866),
     square 0 29499 16316 (-29499) 0 (-41596) (-16316) 41596 0,
     square 0 (-55478) 31881 55478 0 (-26839) (-31881) 26839 0,
     square (-91502) 54495 (-28839) 54495 (-5189) (-15643) (-28839) (-15643) 25100],
    [],
    []⟩

private def colors : List (Quad ℕ) :=
  [⟨0, 1, 2, 3⟩, ⟨0, 2, 1, 3⟩]

private def representativesPart1 : List RawPat :=
  [
    ⟨0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 2⟩, ⟨0, 0, 0, 1, 1, 1⟩,
    ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 0, 1, 1⟩, ⟨0, 0, 1, 0, 1, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩,
    ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩,
    ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 1, 1⟩,
    ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩ ]

private def representativesPart2 : List RawPat :=
  [
    ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩,
    ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩,
    ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1⟩,
    ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩,
    ⟨1, 1, 2, 2, 1, 2⟩ ]

private def representatives : List RawPat :=
  representativesPart1 ++ representativesPart2

private def witnesses : Quad (Quad (Quad (Quad ℕ))) :=
  ⟨⟨⟨⟨0x1220220002a000002220102000a000000270007ffff, 0x425040402250000040103050105000002230103000b, 0x325042101250000042404050224000001230221002b, 0⟩,
      ⟨0x62e0608022e00000606050e010e0000022c010c0014, 0xc020b02090a00000b000a02080a0000090708070717, 0x110210020e2a000010000f020e0200000e270e000d30, 0⟩,
      ⟨0x52e0626012e00000628060e02280000012c02260034, 0xf2210200e220000102211220e0a00000e200e070d37, 0xa220b20082a00000b220c22092a0000082709270737, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0xe260e010d3100000906080607160000022d010d0015, 0x10010f030e0300000b010a03080b00000607050f010f, 0x110310030e2b00000c030b03090b0000062f0609022f, 0⟩,
      ⟨0x102c112c0e1400000b060a0c08140000040703130113, 0x170016001510000014071307121700000b070a0d0815, 0x19271901182700001701160115110000102d112d0e15, 0⟩,
      ⟨0xf2c10260e2c00000c0c0b0c09140000043304120233, 0x1a271a0618370000170616061516000010070f0d0e0d, 0x16271727153700001c261c071b3600000b2d0c2d0935, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x8260926073600000e210e060d360000012d02270035, 0xb230c23092b0000102311230e0b00000629060f0229, 0xa230b21082b00000f2310210e230000052f0627012f, 0⟩,
      ⟨0xb2c0c2c0934000010060f0c0e0c0000043204130232, 0x1c271c061b37000017071607151700000c0d0b0d0915, 0x16261726153600001a261a07183600000f2d10270e2d, 0⟩,
      ⟨0xa2c0b2608340000110c100c0e340000033304270133, 0x16211721153100001921190718210000110d100d0e35, 0x132714271237000016201720153000000a2d0b270835, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0xe280908023000000e040808011000000d2f07130017, 0x10040b04060a00000f050a05051100000e0508090111, 0x11050c050631000010050b05060b00000e2909090231, 0⟩,
      ⟨0x102e0b08040a0000112e0a0e031600000e1208120116, 0x1702140a0b0a00001602130a0a100000150d12150817, 0x192a1704103000001904160411300000182a150f0e17, 0⟩,
      ⟨0xf2e0c0e0436000010280b0e041400000e2e09120236, 0x1a2a1708100a00001a0816080f100000183515130e10, 0x162a1c280b300000172a1c0a0c30000015351b330937, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x182b150e0e160000150c1214081600000e1308130117, 0x19051605113100001603130b0a110000112f0a0f0317, 0x192b1705103100001703140b0b0b0000102f0b09040b, 0⟩,
      ⟨0x1a0e160e0f160000160c13140a1600000f130a130517, 0x1f021e0a161000001e071d1713170000160d13150a17, 0x20051f051a1100001f031e0b161100001a0f160f0f17, 0⟩,
      ⟨0x1a34170e10140000170c14140b14000010120b120614, 0x20371f0e191600001f0c1e1416160000191316131137, 0x1f37223317370000223621171c17000017351c150c37, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x15341b3209360000183415120e1100000e2f09130237, 0x172b1c0b0c3100001a0916090f11000010290b0f0415, 0x162b1c290b3100001a2b1709100b00000f2f0c0f0437, 0⟩,
      ⟨0x17341c140c360000191216121136000010130b130615, 0x223721161c1600001f0d1e1516170000170d14150b15, 0x1f3622321736000020361f0f191700001a35170f1015, 0⟩,
      ⟨0x16341c320b360000193417121036000011130c130637, 0x1f3122291731000020131f131a170000193517131037, 0x1e372133143700001f3022281730000016351c330b37, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0x8280e240130000009280e08022a000007330d330037, 0xb251025062b00000c2511250611000009290e09022b, 0xa250f25053100000b241024062a000008290e250131, 0⟩,
      ⟨0xb2e1008043400000c2e0f0e0416000009320e0e0234, 0x1c2a170a0c1000001c08160a0b1000001b3515150917, 0x16281a280f30000017281a0a102a0000153318330e30, 0⟩,
      ⟨0xa2e110e033600000b28100e042a000008320e320136, 0x16241924111000001724190a10100000152f18240e37, 0x132a16220a300000142a17220b2a00001235152d0837, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x153218320e3100001b3415140916000009330e0f0235, 0x17291a0b102b00001c09160b0b1100000c2f0f0f0417, 0x16291a290f3100001c2b170b0c1100000b2f10090435, 0⟩,
      ⟨0x17321914101600001c1216140b1600000c3311330617, 0x22351f101710000021131e17141700001c1316150b17, 0x1f3320331a37000022341f1117110000173319151017, 0⟩,
      ⟨0x16321932111600001c3417140c1600000b3310330635, 0x1f2f201619370000222b1f1617160000172f1a151035, 0x1e351f2d16370000213622261c3600001435172d0b35, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x1234152c08360000152e18250e36000008330e330137, 0x142b17230b2b00001725190b101100000b29100f042b, 0x132b16230a31000016251925111100000a2f110f0337, 0⟩,
      ⟨0x1434172c0b340000172e1a14103400000b3210320634, 0x213722271c370000222a1f17171700001c3517150c17, 0x1e341f2c163600001f2e201719360000163319331117, 0⟩,
      ⟨0x1334162c0a360000162e1a2e0f3600000a330f330537, 0x1e2b1f23163100001f2520251a310000162f1a2f0f37, 0x1d371e27133700001e2a1f22163000001335162d0a37, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩⟩

private def cert := certificate positive negative caps squares colors representatives witnesses

private theorem metadata :
    checkCertMeta 1197 ![4, 5, 5] ![315, 470, 470] subs cert = true :=
  checkCertMeta_of_buildBinLookup 1197 ![4, 5, 5] ![315, 470, 470] subs cert
    ⟨0, 0, 0, 0, 0, 0⟩ 8 ⟨0, 1, 2, 3⟩ 4
    (by decide) (by decide) (by decide) rfl (by decide) rfl (by decide) (by decide)

private theorem stars : mixedTest positive negative ![315, 470, 470] 59 :=
  mixedTest_of_checkMixedTestQuad (by decide)

private theorem orbitsPart1 :
    checkOrbitsFast (1197 - 3) positive negative caps squares colors allRawVps representativesPart1 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbitsPart2 :
    checkOrbitsFast (1197 - 3) positive negative caps squares colors allRawVps representativesPart2 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbits :
    checkOrbitsFast (1197 - 3) positive negative caps squares colors allRawVps representatives = true :=
  checkOrbitsFast_append orbitsPart1 orbitsPart2

private theorem coverage0 :
    checkWitnessSlice3 4 5 5 35 2 cert.repsTree cert.colsTree 0 witnesses.b0 = true := by
  decide

private theorem coverage1 :
    checkWitnessSlice3 4 5 5 35 2 cert.repsTree cert.colsTree 1 witnesses.b1 = true := by
  decide

private theorem coverage2 :
    checkWitnessSlice3 4 5 5 35 2 cert.repsTree cert.colsTree 2 witnesses.b2 = true := by
  decide

private theorem coverage :
    checkAllPatsQuad ![4, 5, 5] 35 2 cert.repsTree cert.colsTree allRawVpsTree witnesses = true :=
  checkAllPatsQuad_three_of_slices coverage0 coverage1 coverage2

end Ramsey4_5_5

open Ramsey4_5_5 in
/-- `R(4, 5, 5) ≤ 1197` under the three-color hypotheses. -/
theorem ramsey_4_5_5_mixed (h : ThreeColorCliqueHypotheses) :
    RamseyUpperBound ![4, 5, 5] 1197 := by
  refine ramseyUpperBound_of_mixedCert (u := 315) (v := 470) (w := 470) (by decide)
    ?_ (subs := subs) ?_ cert metadata (by decide) (by decide) stars orbits coverage
  · intro i
    fin_cases i
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_5_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor4_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        h.threeColor4_4_5
  · intro j
    fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        h.twoColor4_5
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        h.twoColor5_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_3_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_4_4
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        h.threeColor3_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        h.threeColor3_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor4_4_4
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 2, some 0] (by decide)
        h.threeColor3_4_5

namespace Ramsey3_6_6

private def subs : Fin 6 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 4, 6], 40)
  | ⟨1, _⟩ => (![2, 5, 5], 46)
  | ⟨2, _⟩ => (![2, 5, 6], 85)
  | ⟨3, _⟩ => (![2, 6, 6], 160)
  | ⟨4, _⟩ => (![3, 4, 6], 245)
  | ⟨5, _⟩ => (![3, 6, 4], 245)

private def positive : Weights :=
  ⟨⟨⟨13108926081303, 5698574960466, 5698574960466, 0⟩, ⟨5698574960466, 10583289509960, 0, 0⟩, ⟨5698574960466, 0, 10583289509960, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨5698574960466, 10583289509960, 0, 0⟩, ⟨10583289509960, 0, 1779855321725, 0⟩, ⟨0, 1779855321725, 1779855321725, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨5698574960466, 0, 10583289509960, 0⟩, ⟨0, 1779855321725, 1779855321725, 0⟩, ⟨10583289509960, 1779855321725, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def negative : Weights :=
  ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 13110721072018, 0⟩, ⟨0, 13110721072018, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 13110721072018, 0⟩, ⟨0, 4680085303169, 0, 0⟩, ⟨13110721072018, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 13110721072018, 0, 0⟩, ⟨13110721072018, 0, 0, 0⟩, ⟨0, 0, 4680085303169, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def caps : Quad (Quad (Quad (List CapNat))) :=
  ⟨⟨⟨[], [⟨1500845065799, none, some 1, some 1, 244, 4, ⟨0, 6, 0, 0⟩⟩,
        ⟨2711173232044, some 0, some 1, some 1, 39, 0, ⟨1, 6, 0, 0⟩⟩,
        ⟨14807, none, some 0, some 1, 84, 2, ⟨2, 4, 0, 0⟩⟩], [], []⟩,
     ⟨[], [⟨162, none, none, some 0, 159, 3, ⟨4, 0, 0, 0⟩⟩,
        ⟨44549, some 0, some 2, some 1, 45, 1, ⟨1, 4, 2, 0⟩⟩], [⟨36192, some 0, some 1, some 2, 45, 1, ⟨1, 2, 4, 0⟩⟩,
        ⟨939435390, some 0, some 2, some 1, 45, 1, ⟨1, 4, 2, 0⟩⟩,
        ⟨234856758, some 1, some 2, some 0, 45, 1, ⟨4, 1, 2, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [⟨18598138379, none, some 1, some 1, 243, 4, ⟨0, 6, 0, 0⟩⟩,
        ⟨469713517, some 0, some 1, some 1, 39, 0, ⟨1, 6, 0, 0⟩⟩], [⟨17516, some 0, none, none, 159, 3, ⟨1, 0, 0, 0⟩⟩,
        ⟨2037, some 0, none, some 1, 84, 2, ⟨1, 4, 0, 0⟩⟩,
        ⟨2878, none, some 2, some 2, 244, 5, ⟨0, 0, 6, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩⟩

private def squares : Quad (List SqNat) :=
  ⟨[square 0 (-6) 6 (-6) 50 0 6 0 (-50),
     square 0 30 30 30 (-32) 25 30 25 (-32),
     square 0 3449 3449 3449 2027 (-5636) 3449 (-5636) 2027,
     square 0 (-419195) (-419195) 419195 0 0 419195 0 0,
     square 0 (-626303) 626303 (-626303) (-154648) 0 626303 0 154648,
     square 0 626303 (-626303) (-626303) 0 (-154728) 626303 154728 0],
    [square (-4304) 490 5681 490 (-2139) (-4804) 5681 (-4804) 9247,
     square 0 (-93426) (-98799) 93426 0 14847 98799 (-14847) 0,
     square 85008 127870 30648 127870 73869 (-56437) 30648 (-56437) (-53197),
     square 0 302371 (-281397) (-302371) 0 30141 281397 (-30141) 0,
     square (-598738) 289708 (-285850) 289708 (-50287) 2060 (-285850) 2060 32407],
    [],
    []⟩

private def colors : List (Quad ℕ) :=
  [⟨0, 1, 2, 3⟩, ⟨0, 2, 1, 3⟩]

private def representativesPart1 : List RawPat :=
  [
    ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩,
    ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩,
    ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩,
    ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩ ]

private def representativesPart2 : List RawPat :=
  [
    ⟨0, 1, 1, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩,
    ⟨0, 1, 1, 2, 2, 0⟩, ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 2, 1, 0⟩,
    ⟨0, 1, 2, 2, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩,
    ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩ ]

private def representatives : List RawPat :=
  representativesPart1 ++ representativesPart2

private def witnesses : Quad (Quad (Quad (Quad ℕ))) :=
  ⟨⟨⟨⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x1250104ffff000001010005ffff0000ffffffffffff, 0x250121ffff000001240105ffff0000ffffffffffff, 0⟩,
      ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0x7020602040a000006000502030a0000040703070217, 0xc020b02092a00000b000a0209020000092709000830, 0⟩,
      ⟨0xffffffffffff0000ffffffffffff0000ffffffffffff, 0xa220b20092200000b220c22090a0000092009070837, 0x5220620032a000006220722042a0000032704270237, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x9260901083100000406030602160000ffffffffffff, 0xb010a030903000006010503030b0000ffffffffffff, 0xc030b03092b000007030603040b0000ffffffffffff, 0⟩,
      ⟨0xb2c0c2c091400000606050c0314000001070013ffff, 0x12001100101000000f070e070d1700000607050d0315, 0x142714011327000012011101101100000b2d0c2d0915, 0⟩,
      ⟨0xa2c0b26092c0000070c060c0414000001330112ffff, 0x152715061337000012061106101600000b070a0d090d, 0x11271227103700001726170716360000062d072d0435, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x3260426023600000921090608360000ffffffffffff, 0x6230723042b00000b230c23090b0000ffffffffffff, 0x5230621032b00000a230b2109230000ffffffffffff, 0⟩,
      ⟨0x62c072c043400000b060a0c090c000001320113ffff, 0x17271706163700001207110710170000070d060d0415, 0x112612261036000015261507133600000a2d0b27092d, 0⟩,
      ⟨0x52c0626033400000c0c0b0c0934000000330127ffff, 0x112112211031000014211407132100000c0d0b0d0935, 0xe270f270d3700001120122010300000052d06270335, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0x9280408ffff000009040308ffff0000082f0213ffff, 0xb040604ffff00000a050505ffff000009050309ffff, 0xc050705ffff00000b050605ffff000009290409ffff, 0⟩,
      ⟨0xb2e0608010a00000c2e050e0016000009120312ffff, 0x12020f0a060a000011020e0a05100000100d0d150317, 0x142a12040b300000140411040c300000132a100f0917, 0⟩,
      ⟨0xa2e070e013600000b28060e01140000092e0412ffff, 0x152a12080b0a0000150811080a100000133510130910, 0x112a172806300000122a170a07300000103516330437, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x132b100e09160000100c0d140316000009130313ffff, 0x140511050c31000011030e0b051100000c2f050f0017, 0x142b12050b31000012030f0b060b00000b2f0609010b, 0⟩,
      ⟨0x150e110e0a160000110c0e14051600000a130513ffff, 0x1a02190a11100000190718170e170000110d0e150517, 0x1b051a05151100001a03190b11110000150f110f0a17, 0⟩,
      ⟨0x1534120e0b140000120c0f14061400000b120612ffff, 0x1b371a0e141600001a0c191411160000141311130c37, 0x1a371d33123700001d361c1717170000123517150737, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x10341632043600001334101209110000092f0413ffff, 0x122b170b07310000150911090a1100000b29060f0115, 0x112b172906310000152b12090b0b00000a2f070f0137, 0⟩,
      ⟨0x1234171407360000141211120c3600000b130613ffff, 0x1d371c16171600001a0d191511170000120d0f150615, 0x1a361d32123600001b361a0f141700001535120f0b15, 0⟩,
      ⟨0x1134173206360000143412120b3600000c130713ffff, 0x1a311d29123100001b131a1315170000143512130b37, 0x19371c330f3700001a301d2812300000113517330637, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0x3280924ffff000004280908ffff000002330833ffff, 0x6250b25ffff000007250c25ffff000004290909ffff, 0x5250a25ffff000006240b24ffff000003290925ffff, 0⟩,
      ⟨0x62e0b0801340000072e0a0e011600000432090effff, 0x172a120a071000001708110a06100000163510150417, 0x112815280a3000001228150a0b2a0000103313330930, 0⟩,
      ⟨0x52e0c0e0036000006280b0e012a000003320932ffff, 0x112414240c1000001224140a0b100000102f13240937, 0xe2a1122053000000f2a1222062a00000d35102d0337, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x103213320931000016341014041600000433090fffff, 0x1229150b0b2b00001709110b06110000072f0a0f0117, 0x112915290a310000172b120b07110000062f0b090135, 0⟩,
      ⟨0x123214140b160000171211140616000007330c33ffff, 0x1d351a10121000001c1319170f170000171311150617, 0x1a331b33153700001d341a1112110000123314150b17, 0⟩,
      ⟨0x113214320c160000173412140716000006330b33ffff, 0x1a2f1b16143700001d2b1a1612160000122f15150b35, 0x19351a2d113700001c361d26173600000f35122d0635, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0xd34102c03360000102e13250936000003330933ffff, 0xf2b1223062b00001225140b0b11000006290b0f012b, 0xe2b112305310000112514250c110000052f0c0f0037, 0⟩,
      ⟨0xf34122c06340000122e15140b34000006320b32ffff, 0x1c371d27173700001d2a1a1712170000173512150717, 0x19341a2c113600001a2e1b1714360000113314330c17, 0⟩,
      ⟨0xe34112c05360000112e152e0a36000005330a33ffff, 0x192b1a23113100001a251b2515310000112f152f0a37, 0x183719270e370000192a1a22113000000e35112d0537, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩⟩

private def cert := certificate positive negative caps squares colors representatives witnesses

private theorem metadata :
    checkCertMeta 1314 ![3, 6, 6] ![159, 618, 618] subs cert = true :=
  checkCertMeta_of_buildBinLookup 1314 ![3, 6, 6] ![159, 618, 618] subs cert
    ⟨0, 0, 0, 0, 0, 0⟩ 8 ⟨0, 1, 2, 3⟩ 4
    (by decide) (by decide) (by decide) rfl (by decide) rfl (by decide) (by decide)

private theorem stars : mixedTest positive negative ![159, 618, 618] 82 :=
  mixedTest_of_checkMixedTestQuad (by decide)

private theorem orbitsPart1 :
    checkOrbitsFast (1314 - 3) positive negative caps squares colors allRawVps representativesPart1 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbitsPart2 :
    checkOrbitsFast (1314 - 3) positive negative caps squares colors allRawVps representativesPart2 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbits :
    checkOrbitsFast (1314 - 3) positive negative caps squares colors allRawVps representatives = true :=
  checkOrbitsFast_append orbitsPart1 orbitsPart2

private theorem coverage0 :
    checkWitnessSlice3 3 6 6 30 2 cert.repsTree cert.colsTree 0 witnesses.b0 = true := by
  decide

private theorem coverage1 :
    checkWitnessSlice3 3 6 6 30 2 cert.repsTree cert.colsTree 1 witnesses.b1 = true := by
  decide

private theorem coverage2 :
    checkWitnessSlice3 3 6 6 30 2 cert.repsTree cert.colsTree 2 witnesses.b2 = true := by
  decide

private theorem coverage :
    checkAllPatsQuad ![3, 6, 6] 30 2 cert.repsTree cert.colsTree allRawVpsTree witnesses = true :=
  checkAllPatsQuad_three_of_slices coverage0 coverage1 coverage2

end Ramsey3_6_6

open Ramsey3_6_6 in
/-- `R(3, 6, 6) ≤ 1314` under the three-color hypotheses. -/
theorem ramsey_3_6_6_mixed (h : ThreeColorCliqueHypotheses) :
    RamseyUpperBound ![3, 6, 6] 1314 := by
  refine ramseyUpperBound_of_mixedCert (u := 159) (v := 618) (w := 618) (by decide)
    ?_ (subs := subs) ?_ cert metadata (by decide) (by decide) stars orbits coverage
  · intro i
    fin_cases i
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide) h.twoColor6_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_5_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        h.threeColor3_5_6
  · intro j
    fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        h.twoColor4_6
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        h.twoColor5_5
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        (ramsey_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide) h.twoColor6_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        h.threeColor3_4_6

namespace Ramsey4_4_6

private def subs : Fin 14 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 3, 6], 18)
  | ⟨1, _⟩ => (![2, 4, 5], 25)
  | ⟨2, _⟩ => (![2, 4, 6], 40)
  | ⟨3, _⟩ => (![3, 2, 6], 18)
  | ⟨4, _⟩ => (![3, 3, 5], 57)
  | ⟨5, _⟩ => (![3, 3, 6], 86)
  | ⟨6, _⟩ => (![3, 4, 4], 73)
  | ⟨7, _⟩ => (![3, 4, 5], 137)
  | ⟨8, _⟩ => (![3, 4, 6], 245)
  | ⟨9, _⟩ => (![4, 2, 6], 40)
  | ⟨10, _⟩ => (![4, 3, 5], 137)
  | ⟨11, _⟩ => (![4, 3, 6], 245)
  | ⟨12, _⟩ => (![4, 4, 4], 198)
  | ⟨13, _⟩ => (![4, 4, 5], 471)

private def positive : Weights :=
  ⟨⟨⟨93475663962, 93475663962, 0, 0⟩, ⟨93475663962, 93475663962, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨93475663962, 93475663962, 0, 0⟩, ⟨93475663962, 93475663962, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 93475663962, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def negative : Weights :=
  ⟨⟨⟨0, 0, 35857341029, 0⟩, ⟨0, 0, 35857341029, 0⟩, ⟨35857341029, 35857341029, 26291811642, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 35857341029, 0⟩, ⟨0, 0, 35857341029, 0⟩, ⟨35857341029, 35857341029, 26291811642, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨35857341029, 35857341029, 26291811642, 0⟩, ⟨35857341029, 35857341029, 26291811642, 0⟩, ⟨26291811642, 26291811642, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def caps : Quad (Quad (Quad (List CapNat))) :=
  ⟨⟨⟨[⟨2638236094, some 0, some 0, none, 38, 2, ⟨3, 0, 0, 0⟩⟩,
        ⟨485101764, some 0, some 0, some 1, 17, 0, ⟨3, 4, 0, 0⟩⟩,
        ⟨60265, none, none, some 2, 470, 13, ⟨0, 0, 4, 0⟩⟩], [⟨42223, none, none, some 1, 243, 11, ⟨0, 4, 0, 0⟩⟩,
        ⟨404255656, some 0, some 0, some 1, 17, 0, ⟨3, 4, 0, 0⟩⟩,
        ⟨17593814334, none, some 1, some 1, 39, 9, ⟨0, 6, 0, 0⟩⟩,
        ⟨8658, some 0, some 1, some 1, 17, 3, ⟨1, 6, 0, 0⟩⟩], [⟨7457685087, none, none, some 0, 243, 8, ⟨4, 0, 0, 0⟩⟩,
        ⟨1965905364, none, none, some 1, 244, 11, ⟨0, 4, 0, 0⟩⟩,
        ⟨778478125, some 1, none, none, 244, 11, ⟨0, 1, 0, 0⟩⟩,
        ⟨8228208581, none, some 2, some 2, 197, 12, ⟨0, 0, 6, 0⟩⟩], []⟩,
     ⟨[], [], [⟨5041963378, none, some 0, some 2, 136, 7, ⟨2, 0, 4, 0⟩⟩,
        ⟨2639033160, some 0, some 1, none, 85, 5, ⟨1, 2, 0, 0⟩⟩,
        ⟨617955266, none, some 1, some 2, 136, 10, ⟨0, 2, 4, 0⟩⟩,
        ⟨1790827235, some 0, some 2, none, 136, 7, ⟨1, 0, 2, 0⟩⟩,
        ⟨242537465, some 0, some 2, some 1, 56, 4, ⟨1, 4, 2, 0⟩⟩,
        ⟨3265824355, some 2, some 0, none, 136, 7, ⟨2, 0, 1, 0⟩⟩,
        ⟨40423054, some 2, some 0, some 1, 56, 4, ⟨2, 4, 1, 0⟩⟩,
        ⟨121268733, some 2, some 1, some 0, 56, 4, ⟨4, 2, 1, 0⟩⟩], []⟩,
     ⟨[], [], [⟨8944, some 0, some 0, some 2, 24, 1, ⟨3, 0, 4, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [⟨80845822, some 0, some 2, some 2, 72, 6, ⟨1, 0, 6, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩⟩

private def squares : Quad (List SqNat) :=
  ⟨[square 9632 3711 2215 3711 (-6873) (-3894) 2215 (-3894) (-1231),
     square 0 (-143) (-8507) 143 0 26687 8507 (-26687) 0,
     square 0 (-6555) (-20453) 6555 0 (-6555) 20453 6555 0,
     square (-48112) 29633 (-12899) 29633 (-32417) (-13069) (-12899) (-13069) 19472,
     square 19809 39863 (-28049) 39863 41359 13585 (-28049) 13585 (-22456),
     square 0 62622 (-18307) (-62622) 0 (-5501) 18307 5501 0],
    [],
    [square 40 25 15 25 40 15 15 15 (-83),
     square 3763 0 7034 0 (-3763) (-7034) 7034 (-7034) 0,
     square 0 4865 9412 (-4865) 0 (-9412) (-9412) 9412 0,
     square (-7345) (-13703) 7781 (-13703) (-7345) 7781 7781 7781 (-9676),
     square 0 0 (-18026) 0 0 (-18026) 18026 18026 0,
     square 0 (-26784) 6922 26784 0 (-6922) (-6922) 6922 0,
     square (-34873) 0 9329 0 34873 (-9329) 9329 (-9329) 0],
    []⟩

private def colors : List (Quad ℕ) :=
  [⟨0, 1, 2, 3⟩, ⟨1, 0, 2, 3⟩]

private def representativesPart1 : List RawPat :=
  [
    ⟨0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 2⟩,
    ⟨0, 0, 0, 0, 2, 2⟩, ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 0, 1, 2, 2⟩,
    ⟨0, 0, 0, 2, 2, 2⟩, ⟨0, 0, 1, 0, 1, 2⟩, ⟨0, 0, 1, 0, 2, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩,
    ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩,
    ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 2⟩ ]

private def representativesPart2 : List RawPat :=
  [
    ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 0, 2, 0, 2, 2⟩, ⟨0, 0, 2, 1, 2, 2⟩,
    ⟨0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 2, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0, 2⟩, ⟨0, 0, 2, 2, 1, 1⟩,
    ⟨0, 0, 2, 2, 1, 2⟩, ⟨0, 0, 2, 2, 2, 2⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 2⟩,
    ⟨0, 1, 2, 2, 2, 2⟩, ⟨0, 2, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 2, 1⟩, ⟨0, 2, 2, 2, 2, 2⟩,
    ⟨2, 2, 2, 2, 2, 2⟩ ]

private def representatives : List RawPat :=
  representativesPart1 ++ representativesPart2

private def witnesses : Quad (Quad (Quad (Quad ℕ))) :=
  ⟨⟨⟨⟨0x4020302010a000003000202000a000001070007ffff, 0x702060403040000060105050205000003010203000b, 0x805070504050000070306050305000004030303010b, 0⟩,
      ⟨0xa0209080308000009060537020e00000306020c0014, 0xf020e020d0a00000e0002370c3300000d070c360b17, 0x13021202110200001200062b0e29000011000e2b1017, 0⟩,
      ⟨0x140e0a0e040e00000a0c090e030e0000040c030c0114, 0x15021234110a0000123209340e32000011070e341010, 0x1b021a02180a00001a001937170a0000180717071617, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x11010e2a101600000d060c370b1600000307020d0015, 0x1201062a0e2800000e0102360c32000009070536020f, 0x13031203110300000f030e030d0b00000a0309090309, 0⟩,
      ⟨0x1224092a0e2400000e0602310c290000060705130213, 0x1124032a0d280000103300370b3300000e0702300c28, 0x13250a250f2500001125032b0d2900001225092b0e25, 0⟩,
      ⟨0x150c122a111400000f0c0e0c0d140000070c06120312, 0x152e072e0f2e0000113203340d320000120706340e2e, 0x1e221a2a1d2a00001d0717371c3500001a0719301715, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x180617061616000011060e3510110000040d030d0115, 0x1a011936170b0000123309350e3300000a0d090f030f, 0x1b031a03180b000015031235110b0000140f0a0f040f, 0⟩,
      ⟨0x1a06193117140000120606350e2f0000070d06130313, 0x1d0617361c340000113303350d3300000f0d0e0d0d15, 0x1e231a2b1d2b0000152f072f0f2f0000150d122b1115, 0⟩,
      ⟨0x1b0c1a0c18140000130c120c110c0000081307130413, 0x1e2c1a341d34000013330a330f330000130d120d110d, 0x210720371f1700001e2d1a351d3500001b0d1a0d1815, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0x11040d08030a00000e270c350210000010130b130017, 0x12040e04090a000006270233053300000e260c340211, 0x13050f050a05000012050e05090b000011050d09030b, 0⟩,
      ⟨0x12210e08060a00000927022f051600000e210c2b0216, 0x112110360e0a000003270035022d00000d260b360c26, 0x13231123122300000a230329092900000f230d2b0e23, 0⟩,
      ⟨0x150e0f0e070e000012270e0e0614000011120d120314, 0x152c1134120a0000072c0332063200000f2c0d340e2c, 0x1e201d0a1a0a00001a271735192d00001d271c371717, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0xf220d2a0e2200000d270b370c2700000e200c2a0217, 0xa2203280928000003260034022c00000926022e0517, 0x1322112212220000112010370e0b000012200e09060b, 0⟩,
      ⟨0x7220324062400000321002b02230000062102250525, 0x422012a032200000127ffff002700000320002a0222, 0x8250425072500000423012b03230000072303250625, 0⟩,
      ⟨0x1522112a12140000112710300e14000012120e120914, 0x142e042e0a2e0000042c0134032c00000a2c032e092e, 0x1b22182a1a22000018271637172700001a20172a1922, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x1d261c36171600000f2d0d350e2d000011130d130315, 0x1a261734192c0000072d03330633000012260e0f0615, 0x1e211d0b1a0b0000152d1135120b0000150f0f0f070f, 0⟩,
      ⟨0x1a21172b192300000a2d032f092f000012130e130915, 0x1826163617260000042d0135032d0000112610310e15, 0x1b23182b1a230000142f042f0a2f00001523112b1215, 0⟩,
      ⟨0x1e261d141a140000132d112d122d000013130f130a13, 0x1b2c18341a2c00000833043307330000132c112c122c, 0x21271f37202700001b2d18351a2d00001e271d151a15, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0x180811080410000017080e37031000001613100f0117, 0x1a0412360a100000193309370911000017090e360311, 0x1b051505141100001a0512370a110000180911090411, 0⟩,
      ⟨0x1a08120807100000192f06370616000017120e310316, 0x1d0811360f100000173303370e1000001c320d360d17, 0x1e251531151000001a290731122900001d290f311117, 0⟩,
      ⟨0x1b0e130e081600001a0e120e071600001812110e0416, 0x1e2e1336131000001a320a36121000001d320f361110, 0x210a1e301b10000020351a371a1000001f151d371817, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x1d280f30111600001c330d370d16000017130e300317, 0x1a28073012280000173203360e110000192e06360617, 0x1e241530151100001d0911370f1100001a0912090711, 0⟩,
      ⟨0x1a240a3012160000172903310e160000192509310917, 0x182804301128000016330137102f0000172803300e17, 0x1b2514311525000018290431112900001a250a311217, 0⟩,
      ⟨0x1e281330131600001d1211300f1600001a1212300a16, 0x1b2e0836132e000018320436112e00001a2e0736122e, 0x212a1b301e2a00001f3518371d170000202a1a301a17, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x1f141d36181600001d330f37111100001813110f0417, 0x20341a361a1100001a330a37121100001a0f120f0717, 0x210b1e311b1100001e2f1337131100001b0f130f0817, 0⟩,
      ⟨0x202b1a311a1600001a2f0737122f00001a1312310a17, 0x1f3418361d16000018330437112f00001d1311310f17, 0x212b1b311e2b00001b2f0837132f00001e2913311317, 0⟩,
      ⟨0x21141e361b1600001e331537151600001b1315131417, 0x21341b361e3400001b331437153300001e3215361517, 0x223721372117000021351b371e35000021151e371b17, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩⟩

private def cert := certificate positive negative caps squares colors representatives witnesses

private theorem metadata :
    checkCertMeta 938 ![4, 4, 6] ![244, 244, 470] subs cert = true :=
  checkCertMeta_of_buildBinLookup 938 ![4, 4, 6] ![244, 244, 470] subs cert
    ⟨0, 0, 0, 0, 0, 0⟩ 8 ⟨0, 1, 2, 3⟩ 4
    (by decide) (by decide) (by decide) rfl (by decide) rfl (by decide) (by decide)

private theorem stars : mixedTest positive negative ![244, 244, 470] 21 :=
  mixedTest_of_checkMixedTestQuad (by decide)

private theorem orbitsPart1 :
    checkOrbitsFast (938 - 3) positive negative caps squares colors allRawVps representativesPart1 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbitsPart2 :
    checkOrbitsFast (938 - 3) positive negative caps squares colors allRawVps representativesPart2 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbits :
    checkOrbitsFast (938 - 3) positive negative caps squares colors allRawVps representatives = true :=
  checkOrbitsFast_append orbitsPart1 orbitsPart2

private theorem coverage0 :
    checkWitnessSlice3 4 4 6 35 2 cert.repsTree cert.colsTree 0 witnesses.b0 = true := by
  decide

private theorem coverage1 :
    checkWitnessSlice3 4 4 6 35 2 cert.repsTree cert.colsTree 1 witnesses.b1 = true := by
  decide

private theorem coverage2 :
    checkWitnessSlice3 4 4 6 35 2 cert.repsTree cert.colsTree 2 witnesses.b2 = true := by
  decide

private theorem coverage :
    checkAllPatsQuad ![4, 4, 6] 35 2 cert.repsTree cert.colsTree allRawVpsTree witnesses = true :=
  checkAllPatsQuad_three_of_slices coverage0 coverage1 coverage2

end Ramsey4_4_6

open Ramsey4_4_6 in
/-- `R(4, 4, 6) ≤ 938` under the three-color hypotheses. -/
theorem ramsey_4_4_6_mixed (h : ThreeColorCliqueHypotheses) :
    RamseyUpperBound ![4, 4, 6] 938 := by
  refine ramseyUpperBound_of_mixedCert (u := 244) (v := 244) (w := 470) (by decide)
    ?_ (subs := subs) ?_ cert metadata (by decide) (by decide) stars orbits coverage
  · intro i
    fin_cases i
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        h.threeColor3_4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor4_4_5
  · intro j
    fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        h.twoColor3_6
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        h.twoColor4_5
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        h.twoColor4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, none, some 1] (by decide)
        h.twoColor3_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_3_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_3_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_4_4
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, none, some 1] (by decide)
        h.twoColor4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        h.threeColor3_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        h.threeColor3_4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor4_4_4
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor4_4_5

namespace Ramsey4_5_6

private def subs : Fin 14 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 4, 6], 40)
  | ⟨1, _⟩ => (![2, 5, 5], 46)
  | ⟨2, _⟩ => (![2, 5, 6], 85)
  | ⟨3, _⟩ => (![3, 3, 6], 86)
  | ⟨4, _⟩ => (![3, 4, 5], 137)
  | ⟨5, _⟩ => (![3, 4, 6], 245)
  | ⟨6, _⟩ => (![3, 5, 4], 137)
  | ⟨7, _⟩ => (![3, 5, 5], 316)
  | ⟨8, _⟩ => (![3, 5, 6], 619)
  | ⟨9, _⟩ => (![4, 3, 5], 137)
  | ⟨10, _⟩ => (![4, 3, 6], 245)
  | ⟨11, _⟩ => (![4, 4, 4], 198)
  | ⟨12, _⟩ => (![4, 5, 3], 137)
  | ⟨13, _⟩ => (![4, 5, 4], 471)

private def positive : Weights :=
  ⟨⟨⟨2680987572850390, 0, 0, 0⟩, ⟨0, 209935708635747, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 209935708635747, 0, 0⟩, ⟨209935708635747, 0, 35611631993279, 0⟩, ⟨0, 35611631993279, 64501882044451, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 35611631993279, 64501882044451, 0⟩, ⟨0, 64501882044451, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def negative : Weights :=
  ⟨⟨⟨0, 710943234665434, 78942596889291, 0⟩, ⟨710943234665434, 0, 65152935829000, 0⟩, ⟨78942596889291, 65152935829000, 55937755084755, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨710943234665434, 0, 65152935829000, 0⟩, ⟨0, 65082922286984, 0, 0⟩, ⟨65152935829000, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨78942596889291, 65152935829000, 55937755084755, 0⟩, ⟨65152935829000, 0, 0, 0⟩, ⟨55937755084755, 0, 2149954767245, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def caps : Quad (Quad (Quad (List CapNat))) :=
  ⟨⟨⟨[⟨141648693, none, some 0, none, 616, 8, ⟨2, 0, 0, 0⟩⟩,
        ⟨672475325010, some 0, some 0, none, 83, 2, ⟨3, 0, 0, 0⟩⟩,
        ⟨1734342005784, some 0, some 0, some 1, 39, 0, ⟨3, 4, 0, 0⟩⟩], [⟨84728, none, none, some 0, 617, 8, ⟨4, 0, 0, 0⟩⟩,
        ⟨141528505, some 0, none, none, 616, 8, ⟨1, 0, 0, 0⟩⟩,
        ⟨1034902531697, none, some 0, some 1, 244, 5, ⟨2, 4, 0, 0⟩⟩,
        ⟨844232256895, some 0, none, some 1, 243, 5, ⟨1, 4, 0, 0⟩⟩,
        ⟨1727918527555, some 0, some 0, some 1, 39, 0, ⟨3, 4, 0, 0⟩⟩,
        ⟨2757971299891, none, some 1, some 1, 244, 10, ⟨0, 6, 0, 0⟩⟩], [⟨141642447, some 0, none, none, 616, 8, ⟨1, 0, 0, 0⟩⟩,
        ⟨36620, some 0, none, some 1, 244, 5, ⟨1, 4, 0, 0⟩⟩,
        ⟨2595142236689, none, some 2, some 2, 470, 13, ⟨0, 0, 6, 0⟩⟩,
        ⟨52638957205, some 0, some 2, some 2, 136, 6, ⟨1, 0, 6, 0⟩⟩,
        ⟨547, some 1, none, some 0, 244, 5, ⟨4, 1, 0, 0⟩⟩], []⟩,
     ⟨[], [⟨98127, none, some 0, some 1, 243, 5, ⟨2, 4, 0, 0⟩⟩,
        ⟨581119825142, some 0, some 0, some 1, 39, 0, ⟨3, 4, 0, 0⟩⟩,
        ⟨13300847070, some 0, some 1, some 1, 85, 3, ⟨1, 6, 0, 0⟩⟩], [⟨785232132347, some 0, none, some 1, 244, 5, ⟨1, 4, 0, 0⟩⟩,
        ⟨910220677636, some 0, some 1, none, 244, 5, ⟨1, 2, 0, 0⟩⟩,
        ⟨15532104206, some 1, none, some 0, 244, 5, ⟨4, 1, 0, 0⟩⟩,
        ⟨15844, some 1, some 0, none, 244, 5, ⟨2, 1, 0, 0⟩⟩,
        ⟨23229279749, some 1, some 0, some 2, 136, 4, ⟨2, 1, 4, 0⟩⟩,
        ⟨291892218548, some 2, some 0, none, 315, 7, ⟨2, 0, 1, 0⟩⟩,
        ⟨6423475236, some 2, some 0, some 1, 136, 4, ⟨2, 4, 1, 0⟩⟩,
        ⟨51063281493, some 1, some 2, some 0, 136, 4, ⟨4, 1, 2, 0⟩⟩,
        ⟨11614639875, some 2, some 1, some 0, 136, 4, ⟨4, 2, 1, 0⟩⟩], []⟩,
     ⟨[], [], [⟨3414, none, none, some 0, 618, 8, ⟨4, 0, 0, 0⟩⟩,
        ⟨580017435426, some 0, some 0, some 2, 45, 1, ⟨3, 0, 4, 0⟩⟩,
        ⟨163043351635, some 0, some 2, some 2, 136, 6, ⟨1, 0, 6, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [⟨98411180321, none, some 1, some 1, 243, 10, ⟨0, 6, 0, 0⟩⟩,
        ⟨31338962181, some 1, some 1, some 2, 136, 9, ⟨0, 3, 4, 0⟩⟩], [⟨367615712366, some 0, none, some 1, 244, 5, ⟨1, 4, 0, 0⟩⟩,
        ⟨8501921233, some 1, none, some 0, 244, 5, ⟨4, 1, 0, 0⟩⟩,
        ⟨21465, none, some 2, some 2, 470, 13, ⟨0, 0, 6, 0⟩⟩,
        ⟨3261879914, some 1, some 2, some 2, 197, 11, ⟨0, 1, 6, 0⟩⟩], []⟩,
     ⟨[], [], [⟨6327, none, none, some 0, 618, 8, ⟨4, 0, 0, 0⟩⟩,
        ⟨39778, some 0, some 1, none, 244, 5, ⟨1, 2, 0, 0⟩⟩,
        ⟨27250184264, some 0, some 1, some 2, 136, 4, ⟨1, 2, 4, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [⟨139230257400, some 0, some 2, some 2, 136, 6, ⟨1, 0, 6, 0⟩⟩,
        ⟨34600842094, some 2, some 2, some 2, 136, 12, ⟨0, 0, 7, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩⟩

private def squares : Quad (List SqNat) :=
  ⟨[square 0 8 (-9) (-10) 0 42 8 (-41) 0,
     square 3 (-9) 19 (-9) 43 (-4) 19 (-4) (-39),
     square 0 306242 (-899707) (-306242) 0 (-250961) 899707 250961 0,
     square (-1045855) 354973 (-489780) 354973 535508 145794 (-489780) 145794 (-165265),
     square (-1051730) (-679725) 440841 (-679725) (-209975) (-22233) 440841 (-22233) 403188,
     square 0 1157694 440086 (-1157694) 0 (-165018) (-440086) 165018 0],
    [square 6 19 45 19 (-71) (-43) 45 (-43) 49,
     square 0 123369 107382 (-123369) 0 (-62062) (-107382) 62062 0,
     square 49738 156610 (-14329) 156610 54929 (-45817) (-14329) (-45817) (-98753),
     square 0 (-327078) 281678 327078 0 (-162806) (-281678) 162806 0,
     square (-667411) 212424 (-280273) 212424 (-246131) 74726 (-280273) 74726 212697],
    [square 0 (-27) (-12) 27 0 66 12 (-65) 0,
     square (-8) 20 (-4) 20 34 (-8) (-4) (-8) (-16),
     square (-104447) (-69947) (-244343) (-69947) 87178 195180 (-244343) 195180 (-17916),
     square 0 361788 154410 (-361788) 0 178087 (-154410) (-178087) 0,
     square 0 225154 (-525232) (-225154) 0 (-2003) 525232 2003 0,
     square (-761342) (-304303) 323351 (-304303) 207523 38485 323351 38485 (-156990)],
    []⟩

private def colors : List (Quad ℕ) :=
  [⟨0, 1, 2, 3⟩]

private def representativesPart1 : List RawPat :=
  [
    ⟨0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 2⟩,
    ⟨0, 0, 0, 0, 2, 2⟩, ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 0, 1, 2, 2⟩,
    ⟨0, 0, 0, 2, 2, 2⟩, ⟨0, 0, 1, 0, 1, 1⟩, ⟨0, 0, 1, 0, 1, 2⟩, ⟨0, 0, 1, 0, 2, 2⟩,
    ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩,
    ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩,
    ⟨0, 0, 1, 2, 0, 2⟩, ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩,
    ⟨0, 0, 2, 0, 2, 2⟩, ⟨0, 0, 2, 1, 1, 1⟩, ⟨0, 0, 2, 1, 1, 2⟩, ⟨0, 0, 2, 1, 2, 2⟩,
    ⟨0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 2, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0, 2⟩, ⟨0, 0, 2, 2, 1, 1⟩,
    ⟨0, 0, 2, 2, 1, 2⟩ ]

private def representativesPart2 : List RawPat :=
  [
    ⟨0, 0, 2, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩,
    ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩,
    ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 1, 2, 2, 2⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 1, 2, 2⟩,
    ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩, ⟨0, 1, 2, 2, 1, 2⟩, ⟨0, 1, 2, 2, 2, 0⟩,
    ⟨0, 1, 2, 2, 2, 1⟩, ⟨0, 1, 2, 2, 2, 2⟩, ⟨0, 2, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 2, 1⟩,
    ⟨0, 2, 2, 2, 2, 2⟩, ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩,
    ⟨1, 1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 1, 2, 2⟩, ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩,
    ⟨1, 1, 2, 2, 2, 2⟩, ⟨1, 2, 2, 2, 2, 1⟩, ⟨1, 2, 2, 2, 2, 2⟩, ⟨2, 2, 2, 2, 2, 2⟩ ]

private def representatives : List RawPat :=
  representativesPart1 ++ representativesPart2

private def witnesses : Quad (Quad (Quad (Quad ℕ))) :=
  ⟨⟨⟨⟨0x4020302010a000003000202000a000001070007ffff, 0x702060403040000060105050205000003010203000b, 0x805070504050000070306050305000004030303010b, 0⟩,
      ⟨0xb020a08030800000a06090e020e00000306020c0014, 0x110210020e0a000010000f020d0a00000e070d070c17, 0x17021602140200001600150213020000140013001217, 0⟩,
      ⟨0x180e0b0e040e00000b0c0a0e030e0000040c030c0114, 0x1b021a02140a00001a001902130a0000140713071210, 0x210220021e0a000020001f021d0a00001e071d071c17, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x14011301121600000e060d060c1600000307020d0015, 0x160115031303000010010f030d0b00000a07090f020f, 0x1703160314030000110310030e0b00000b030a090309, 0⟩,
      ⟨0x1a06190c1314000010060f0c0d140000060705130213, 0x2700260025100000240723072217000010070f0d0d15, 0x2a0129012801000027012601251100001a07190d1315, 0⟩,
      ⟨0x1b0c1a0c14140000110c100c0e140000070c06120312, 0x2c062b062816000027062606251600001607150d130d, 0x32003100301000002f072e072d17000020071f0d1d15, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x1e061d061c1600001406130612110000040d030d0115, 0x20011f031d0b00001a011903130b00000b0d0a0f030f, 0x210320031e0b00001b031a03140b0000180f0b0f040f, 0⟩,
      ⟨0x20061f0c1d1400001606150c130c0000070d06130313, 0x2f062e062d1600002707260725170000110d100d0e15, 0x32013101301100002c072b07281700001b0d1a0d1415, 0⟩,
      ⟨0x210c200c1e140000170c160c140c0000081307130413, 0x32063106301600002a07290728070000170d160d140d, 0x35073407331700003207310730170000210d200d1e15, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0x14040e08030a000013040d080210000012130c130017, 0x160410040a0a000015050f050911000013050d090211, 0x170511050b050000160510050a0b000014050e09030b, 0⟩,
      ⟨0x1a081008060a0000190e0f0e0516000013120d120216, 0x2702240a100a00002602230a0f100000250d22150d17, 0x2a0427041a0a000029042604191000002804250f1317, 0⟩,
      ⟨0x1b0e110e070e00001a0e100e0614000014120e120314, 0x2c082708160a00002b08260815100000281325131310, 0x32022f0a200a000031022e0a1f100000300d2d151d17, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x2805250e13160000250c22140d16000013130d130217, 0x29052605191100002603230b0f110000190f0f0f0517, 0x2a0527051a0b00002703240b100b00001a091009060b, 0⟩,
      ⟨0x2b0e260e15160000260c23140f16000015130f130917, 0x3802370a261000003707361723170000260d23150f17, 0x390538052b1100003803370b261100002b0f260f1517, 0⟩,
      ⟨0x2c0e270e16140000270c241410140000161210120a14, 0x3a0e380e29160000380c371426160000291326131917, 0x3d023c0a311000003c073b172e170000310d2e151f17, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x300c2d141d160000281225121311000014130e130315, 0x31032e0b1f1100002b092609151100001a0f100f0615, 0x32032f0b200b00002c092709160b00001b0f110f070f, 0⟩,
      ⟨0x310c2e141f1600002912261219160000161310130a15, 0x3c063b162e160000380d371526170000270d24151015, 0x3d033c0b311100003a0f380f291700002c0f270f1615, 0⟩,
      ⟨0x320c2f14201400002a1227121a140000171311130b13, 0x3d0c3c1431160000391338132b1700002a1327131a15, 0x3f073e17341700003d0d3c1531170000320d2f152015, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0x1e081408041000001d081308031000001c13120f0117, 0x20041a040b1000001f0519050a1100001d0913090311, 0x21051b051811000020051a050b1100001e0914090411, 0⟩,
      ⟨0x20081608071000001f0e150e061600001d12130e0316, 0x2f08270a111000002e08260a101000002d1325150e17, 0x32042c0a1b10000031042b0a1a100000300f28151417, 0⟩,
      ⟨0x210e170e08160000200e160e071600001e12140e0416, 0x32082a0a171000003108290a161000003013280a1410, 0x350a320a21100000340a310a20100000331530151e17, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x300e2814141600002d1225140e1600001d13130f0317, 0x31052b0b1a1100002e09260b101100001f0f150f0617, 0x32052c0b1b1100002f09270b11110000200916090711, 0⟩,
      ⟨0x310e2914161600002e122614101600001f1319130a17, 0x3c083810271000003b133717241700002e1326151017, 0x3d053a112c1100003c09381127110000310f29151617, 0⟩,
      ⟨0x320e2a14171600002f1227141116000020121a120b16, 0x3d0e39162a1600003c1238162716000031132b151a17, 0x3f0a3d10321000003e153c172f170000341531152017, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x331430141e1600003012280b141100001e13140f0417, 0x340b310b201100003109290b16110000200f160f0717, 0x350b320b2111000032092a0b17110000210f170f0817, 0⟩,
      ⟨0x341431142016000031122b141a16000020131a130b17, 0x3e143c162f1600003c133817271700002f1327151117, 0x3f0b3d11321100003d0f39172a170000320f2a151717, 0⟩,
      ⟨0x351432142116000032122c141b16000021131b131817, 0x3f143d16321600003d133a172c17000032132c151b17, 0x40173f17351700003f153d1732170000351532152117, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩⟩

private def cert := certificate positive negative caps squares colors representatives witnesses

private theorem metadata :
    checkCertMeta 2684 ![4, 5, 6] ![618, 937, 1196] subs cert = true :=
  checkCertMeta_of_buildBinLookup 2684 ![4, 5, 6] ![618, 937, 1196] subs cert
    ⟨0, 0, 0, 0, 0, 0⟩ 8 ⟨0, 1, 2, 3⟩ 4
    (by decide) (by decide) (by decide) rfl (by decide) rfl (by decide) (by decide)

private theorem stars : mixedTest positive negative ![618, 937, 1196] 68 :=
  mixedTest_of_checkMixedTestQuad (by decide)

private theorem orbitsPart1 :
    checkOrbitsFast (2684 - 3) positive negative caps squares colors allRawVps representativesPart1 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbitsPart2 :
    checkOrbitsFast (2684 - 3) positive negative caps squares colors allRawVps representativesPart2 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbits :
    checkOrbitsFast (2684 - 3) positive negative caps squares colors allRawVps representatives = true :=
  checkOrbitsFast_append orbitsPart1 orbitsPart2

private theorem coverage0 :
    checkWitnessSlice3 4 5 6 65 1 cert.repsTree cert.colsTree 0 witnesses.b0 = true := by
  decide

private theorem coverage1 :
    checkWitnessSlice3 4 5 6 65 1 cert.repsTree cert.colsTree 1 witnesses.b1 = true := by
  decide

private theorem coverage2 :
    checkWitnessSlice3 4 5 6 65 1 cert.repsTree cert.colsTree 2 witnesses.b2 = true := by
  decide

private theorem coverage :
    checkAllPatsQuad ![4, 5, 6] 65 1 cert.repsTree cert.colsTree allRawVpsTree witnesses = true :=
  checkAllPatsQuad_three_of_slices coverage0 coverage1 coverage2

end Ramsey4_5_6

open Ramsey4_5_6 in
/-- `R(4, 5, 6) ≤ 2684` under the three-color hypotheses. -/
theorem ramsey_4_5_6_mixed (h : ThreeColorCliqueHypotheses) :
    RamseyUpperBound ![4, 5, 6] 2684 := by
  refine ramseyUpperBound_of_mixedCert (u := 618) (v := 937) (w := 1196) (by decide)
    ?_ (subs := subs) ?_ cert metadata (by decide) (by decide) stars orbits coverage
  · intro i
    fin_cases i
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_5_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_4_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_5_5_mixed h)
  · intro j
    fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        h.twoColor4_6
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        h.twoColor5_5
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        (ramsey_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_3_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        h.threeColor3_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_5_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_5_6
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        h.threeColor3_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        h.threeColor3_4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor4_4_4
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 2, some 0] (by decide)
        h.threeColor3_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        h.threeColor4_4_5

end TruthMines.Results.MulticolorRamsey
