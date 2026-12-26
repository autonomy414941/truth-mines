module

public import TruthMines.Results.MulticolorRamsey.ThreeColorOffDiagonal


/-!
# Three-color Ramsey bounds through the diagonal six-clique case

Each bound uses the hypotheses in `ThreeColorCliqueHypotheses`. For each certificate,
Lean checks the sub-bound indices and clique masks, the mixed star inequalities,
positivity of every symmetrized orbit score and coverage of the labeled patterns.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.MulticolorRamsey

open StarProfiles

/-- The three degree bounds for the diagonal five-clique target are identical. -/
theorem ramsey_5_5_5_mixed (h : ThreeColorCliqueHypotheses) :
    RamseyUpperBound ![5, 5, 5] 3590 := by
  refine ramseyUpperBound_recurrence (by decide : 1 ≤ 3) (t := ![5, 5, 5])
    (B := ![1197, 1197, 1197]) ?_ (by decide)
  have hbase := ramsey_4_5_5_mixed h
  intro i
  fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide) hbase
  · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide) hbase
  · exact ramseyUpperBound_of_colorCollapse ![some 1, some 2, some 0] (by decide) hbase

namespace Ramsey4_6_6

private def subs : Fin 11 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 5, 6], 85)
  | ⟨1, _⟩ => (![2, 6, 6], 160)
  | ⟨2, _⟩ => (![3, 4, 6], 245)
  | ⟨3, _⟩ => (![3, 5, 5], 316)
  | ⟨4, _⟩ => (![3, 5, 6], 619)
  | ⟨5, _⟩ => (![3, 6, 5], 619)
  | ⟨6, _⟩ => (![3, 6, 6], 1314)
  | ⟨7, _⟩ => (![4, 3, 6], 245)
  | ⟨8, _⟩ => (![4, 4, 6], 938)
  | ⟨9, _⟩ => (![4, 5, 4], 471)
  | ⟨10, _⟩ => (![4, 6, 4], 938)

private def positive : Weights :=
  ⟨⟨⟨650399828159221504, 52399377173545064, 52399377173545064, 0⟩, ⟨52399377173545064, 0, 0, 0⟩, ⟨52399377173545064, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨52399377173545064, 0, 0, 0⟩, ⟨0, 27269678902097872, 23870079154947116, 0⟩, ⟨0, 23870079154947116, 23870079154947116, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨52399377173545064, 0, 0, 0⟩, ⟨0, 23870079154947116, 23870079154947116, 0⟩, ⟨0, 23870079154947116, 27269678902097872, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def negative : Weights :=
  ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 55739451891202928, 63572679401089192, 0⟩, ⟨0, 63572679401089192, 55739451891202928, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 55739451891202928, 63572679401089192, 0⟩, ⟨55739451891202928, 0, 0, 0⟩, ⟨63572679401089192, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 63572679401089192, 55739451891202928, 0⟩, ⟨63572679401089192, 0, 0, 0⟩, ⟨55739451891202928, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def caps : Quad (Quad (Quad (List CapNat))) :=
  ⟨⟨⟨[⟨161774812, none, some 0, none, 1311, 6, ⟨2, 0, 0, 0⟩⟩,
        ⟨768956237214869, some 0, some 0, none, 158, 1, ⟨3, 0, 0, 0⟩⟩], [⟨77941677, some 0, none, none, 1311, 6, ⟨1, 0, 0, 0⟩⟩,
        ⟨573182857673206, none, some 1, some 1, 937, 8, ⟨0, 6, 0, 0⟩⟩,
        ⟨25376756816800, some 0, some 1, some 1, 244, 2, ⟨1, 6, 0, 0⟩⟩], [], []⟩,
     ⟨[], [⟨12416793, none, none, some 0, 1313, 6, ⟨4, 0, 0, 0⟩⟩,
        ⟨41202836085599, some 0, some 0, some 1, 84, 0, ⟨3, 4, 0, 0⟩⟩,
        ⟨138391229561266, some 0, some 1, some 1, 244, 2, ⟨1, 6, 0, 0⟩⟩], [⟨7617842, some 0, none, some 1, 618, 4, ⟨1, 4, 0, 0⟩⟩,
        ⟨517398308832, some 0, some 1, some 2, 315, 3, ⟨1, 2, 4, 0⟩⟩,
        ⟨1302217, none, some 2, some 0, 618, 5, ⟨4, 0, 2, 0⟩⟩,
        ⟨79955787, some 0, some 2, some 1, 315, 3, ⟨1, 4, 2, 0⟩⟩,
        ⟨31449951991998, some 1, some 2, some 0, 315, 3, ⟨4, 1, 2, 0⟩⟩,
        ⟨39977895, some 2, some 1, some 0, 315, 3, ⟨4, 2, 1, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [⟨76008723886102, some 0, some 1, some 1, 244, 2, ⟨1, 6, 0, 0⟩⟩,
        ⟨4369579982106, some 1, some 1, some 1, 244, 7, ⟨0, 7, 0, 0⟩⟩], [⟨8703622, some 0, none, none, 1313, 6, ⟨1, 0, 0, 0⟩⟩,
        ⟨487366352, some 0, none, some 1, 618, 4, ⟨1, 4, 0, 0⟩⟩,
        ⟨27344507730687, some 1, none, some 0, 618, 4, ⟨4, 1, 0, 0⟩⟩,
        ⟨1835843, none, some 2, some 2, 937, 10, ⟨0, 0, 6, 0⟩⟩,
        ⟨4369579982108, some 1, some 2, some 2, 470, 9, ⟨0, 1, 6, 0⟩⟩], []⟩,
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
  ⟨[square 0 (-6233666) 6233666 6233666 0 3424491 (-6233666) (-3424491) 0,
     square 0 (-6233666) 6233666 (-6233666) (-3870211) 0 6233666 0 3870211,
     square 0 (-8015956) (-8015956) 8015956 0 0 8015956 0 0,
     square 29155777 292608 292608 292608 (-2211747) 592267 292608 592267 (-2211747)],
    [square 635 140 834 140 (-2725) (-74) 834 (-75) 1412,
     square 0 (-59) 1539 59 0 2037 (-1539) (-2037) 0,
     square 0 2730587 (-5447809) (-2730587) 0 4195251 5447809 (-4195251) 0,
     square 684168 (-7340440) 821389 (-7340440) 502068 2773739 821389 2773739 1440609,
     square 0 (-9741444) (-3223275) 9741444 0 2154836 3223275 (-2154836) 0,
     square (-14862747) (-14503) (-4545452) (-14503) (-3079941) 1781882 (-4545452) 1781882 6305842],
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
    checkCertMeta 6507 ![4, 6, 6] ![1313, 2683, 2683] subs cert = true :=
  checkCertMeta_of_buildBinLookup 6507 ![4, 6, 6] ![1313, 2683, 2683] subs cert
    ⟨0, 0, 0, 0, 0, 0⟩ 8 ⟨0, 1, 2, 3⟩ 4
    (by decide) (by decide) (by decide) rfl (by decide) rfl (by decide) (by decide)

private theorem stars : mixedTest positive negative ![1313, 2683, 2683] 173 :=
  mixedTest_of_checkMixedTestQuad (by decide)

private theorem orbitsPart1 :
    checkOrbitsFast (6507 - 3) positive negative caps squares colors allRawVps representativesPart1 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbitsPart2 :
    checkOrbitsFast (6507 - 3) positive negative caps squares colors allRawVps representativesPart2 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbits :
    checkOrbitsFast (6507 - 3) positive negative caps squares colors allRawVps representatives = true :=
  checkOrbitsFast_append orbitsPart1 orbitsPart2

private theorem coverage0 :
    checkWitnessSlice3 4 6 6 35 2 cert.repsTree cert.colsTree 0 witnesses.b0 = true := by
  decide

private theorem coverage1 :
    checkWitnessSlice3 4 6 6 35 2 cert.repsTree cert.colsTree 1 witnesses.b1 = true := by
  decide

private theorem coverage2 :
    checkWitnessSlice3 4 6 6 35 2 cert.repsTree cert.colsTree 2 witnesses.b2 = true := by
  decide

private theorem coverage :
    checkAllPatsQuad ![4, 6, 6] 35 2 cert.repsTree cert.colsTree allRawVpsTree witnesses = true :=
  checkAllPatsQuad_three_of_slices coverage0 coverage1 coverage2

end Ramsey4_6_6

open Ramsey4_6_6 in
/-- `R(4, 6, 6) ≤ 6507` under the three-color hypotheses. -/
theorem ramsey_4_6_6_mixed (h : ThreeColorCliqueHypotheses) :
    RamseyUpperBound ![4, 6, 6] 6507 := by
  refine ramseyUpperBound_of_mixedCert (u := 1313) (v := 2683) (w := 2683) (by decide)
    ?_ (subs := subs) ?_ cert metadata (by decide) (by decide) stars orbits coverage
  · intro i
    fin_cases i
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_3_6_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        (ramsey_4_5_6_mixed h)
  · intro j
    fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        (ramsey_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide) h.twoColor6_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_5_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_5_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        h.threeColor3_5_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_3_6_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        h.threeColor3_4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_4_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        h.threeColor4_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        (ramsey_4_4_6_mixed h)

namespace Ramsey5_5_6

private def subs : Fin 11 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![2, 5, 6], 85)
  | ⟨1, _⟩ => (![3, 4, 6], 245)
  | ⟨2, _⟩ => (![3, 5, 5], 316)
  | ⟨3, _⟩ => (![3, 5, 6], 619)
  | ⟨4, _⟩ => (![4, 3, 6], 245)
  | ⟨5, _⟩ => (![4, 4, 5], 471)
  | ⟨6, _⟩ => (![4, 4, 6], 938)
  | ⟨7, _⟩ => (![4, 5, 4], 471)
  | ⟨8, _⟩ => (![4, 5, 5], 1197)
  | ⟨9, _⟩ => (![5, 3, 6], 619)
  | ⟨10, _⟩ => (![5, 5, 4], 1197)

private def positive : Weights :=
  ⟨⟨⟨8820963096197080, 0, 0, 0⟩, ⟨0, 0, 2440382773813207, 0⟩, ⟨0, 2440382773813207, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 2440382773813207, 0⟩, ⟨0, 8820963096197080, 0, 0⟩, ⟨2440382773813207, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 2440382773813207, 0, 0⟩, ⟨2440382773813207, 0, 0, 0⟩, ⟨0, 0, 6230114690096685, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def negative : Weights :=
  ⟨⟨⟨0, 2128759322317130, 1788768285130332, 0⟩, ⟨2128759322317130, 2128759322317130, 0, 0⟩, ⟨1788768285130332, 0, 2331119520227774, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨2128759322317130, 2128759322317130, 0, 0⟩, ⟨2128759322317130, 0, 1788768285130332, 0⟩, ⟨0, 1788768285130332, 2331119520227774, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨1788768285130332, 0, 2331119520227774, 0⟩, ⟨0, 1788768285130332, 2331119520227774, 0⟩, ⟨2331119520227774, 2331119520227774, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def caps : Quad (Quad (Quad (List CapNat))) :=
  ⟨⟨⟨[⟨775156, none, some 0, some 0, 617, 3, ⟨6, 0, 0, 0⟩⟩,
        ⟨413731137760, some 0, some 0, some 0, 84, 0, ⟨7, 0, 0, 0⟩⟩,
        ⟨1400025023117, some 0, some 0, some 1, 244, 1, ⟨3, 4, 0, 0⟩⟩], [⟨609589, none, some 0, some 1, 937, 6, ⟨2, 4, 0, 0⟩⟩,
        ⟨1304680500061, some 0, some 0, some 1, 244, 1, ⟨3, 4, 0, 0⟩⟩,
        ⟨14463323240894, none, some 1, some 1, 618, 9, ⟨0, 6, 0, 0⟩⟩,
        ⟨318386614704, some 0, some 1, some 1, 244, 4, ⟨1, 6, 0, 0⟩⟩], [⟨2072417287204, some 0, none, some 1, 937, 6, ⟨1, 4, 0, 0⟩⟩,
        ⟨7487295909672, none, some 2, some 2, 1196, 10, ⟨0, 0, 6, 0⟩⟩,
        ⟨617501, some 0, some 2, some 2, 470, 7, ⟨1, 0, 6, 0⟩⟩,
        ⟨4167345622475, some 1, some 0, none, 937, 6, ⟨2, 1, 0, 0⟩⟩], []⟩,
     ⟨[], [], [⟨3761588367881, some 0, none, some 1, 937, 6, ⟨1, 4, 0, 0⟩⟩,
        ⟨5491223368290, none, some 0, some 2, 1196, 8, ⟨2, 0, 4, 0⟩⟩,
        ⟨1441165337840, some 0, some 1, none, 937, 6, ⟨1, 2, 0, 0⟩⟩,
        ⟨3881199241588, some 0, some 2, none, 1196, 8, ⟨1, 0, 2, 0⟩⟩,
        ⟨158831609835, some 0, some 2, some 1, 470, 5, ⟨1, 4, 2, 0⟩⟩,
        ⟨1551941645626, some 2, some 0, none, 1196, 8, ⟨2, 0, 1, 0⟩⟩,
        ⟨47672261528, some 2, some 0, some 1, 470, 5, ⟨2, 4, 1, 0⟩⟩,
        ⟨79415804918, some 2, some 1, some 0, 470, 5, ⟨4, 2, 1, 0⟩⟩], []⟩,
     ⟨[], [], [⟨598433, some 0, some 0, none, 618, 3, ⟨3, 0, 0, 0⟩⟩,
        ⟨360786649841, some 0, some 0, some 2, 315, 2, ⟨3, 0, 4, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [⟨52943870418, some 0, some 2, some 2, 470, 7, ⟨1, 0, 6, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩⟩

private def squares : Quad (List SqNat) :=
  ⟨[square 0 2 0 (-2) 0 (-2107) 0 2107 0,
     square 311147 (-969147) 615983 (-969147) 159923 (-801) 615983 (-801) 36677,
     square 0 (-839191) 1277342 839191 0 (-971) (-1277342) 971 0,
     square (-1507968) (-135014) 338840 (-135014) (-1661045) (-249504) 338840 (-249504) 1507794,
     square 0 1702741 1118672 (-1702741) 0 1478 (-1118672) (-1478) 0],
    [],
    [square 0 (-1991) (-1333) 1991 0 1333 1333 (-1333) 0,
     square 160276 (-17971) 150190 (-17971) 160276 150190 150190 150190 (-838676),
     square 0 (-466338) 348198 466338 0 (-348198) (-348198) 348198 0,
     square (-956684) 0 348201 0 956684 (-348201) 348201 (-348201) 0,
     square 0 0 995536 0 0 995536 (-995536) (-995536) 0],
    []⟩

private def colors : List (Quad ℕ) :=
  [⟨0, 1, 2, 3⟩, ⟨1, 0, 2, 3⟩]

private def representativesPart1 : List RawPat :=
  [
    ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 0, 1, 1⟩,
    ⟨0, 0, 0, 0, 1, 2⟩, ⟨0, 0, 0, 0, 2, 2⟩, ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩,
    ⟨0, 0, 0, 1, 2, 2⟩, ⟨0, 0, 0, 2, 2, 2⟩, ⟨0, 0, 1, 0, 1, 2⟩, ⟨0, 0, 1, 0, 2, 2⟩,
    ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 2⟩,
    ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩ ]

private def representativesPart2 : List RawPat :=
  [
    ⟨0, 0, 1, 2, 0, 2⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 0, 2, 0, 2, 2⟩,
    ⟨0, 0, 2, 1, 2, 2⟩, ⟨0, 0, 2, 2, 0, 0⟩, ⟨0, 0, 2, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0, 2⟩,
    ⟨0, 0, 2, 2, 1, 1⟩, ⟨0, 0, 2, 2, 1, 2⟩, ⟨0, 0, 2, 2, 2, 2⟩, ⟨0, 1, 2, 2, 1, 0⟩,
    ⟨0, 1, 2, 2, 1, 2⟩, ⟨0, 1, 2, 2, 2, 2⟩, ⟨0, 2, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 2, 1⟩,
    ⟨0, 2, 2, 2, 2, 2⟩, ⟨2, 2, 2, 2, 2, 2⟩ ]

private def representatives : List RawPat :=
  representativesPart1 ++ representativesPart2

private def witnesses : Quad (Quad (Quad (Quad ℕ))) :=
  ⟨⟨⟨⟨0x5020402020a000004000302010a0000020701070017, 0x802070404040000070106050305000004010303010b, 0x905080505050000080307050405000005030403020b, 0⟩,
      ⟨0xb020a08040800000a060637030e00000406030c0114, 0x10020f020e0a00000f0003370d3300000e070d360c17, 0x14021302120200001300072b0f29000012000f2b1117, 0⟩,
      ⟨0x150e0b0e050e00000b0c0a0e040e0000050c040c0214, 0x16021334120a000013320a340f32000012070f341110, 0x1c021b02190a00001b001a37180a0000190718071717, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x12010f2a111600000e060d370c1600000407030d0115, 0x1301072a0f2800000f0103360d3200000a070636030f, 0x140313031203000010030f030e0b00000b030a090409, 0⟩,
      ⟨0x13240a2a0f2400000f0603310d290000070706130313, 0x1224042a0e280000113301370c3300000f0703300d28, 0x14250b25102500001225042b0e29000013250a2b0f25, 0⟩,
      ⟨0x160c132a12140000100c0f0c0e140000080c07120412, 0x162e082e102e0000123204340e320000130707340f2e, 0x1f221b2a1e2a00001e0718371d3500001b071a301815, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x190618061716000012060f3511110000050d040d0215, 0x1b011a36180b000013330a350f3300000b0d0a0f040f, 0x1c031b03190b000016031335120b0000150f0b0f050f, 0⟩,
      ⟨0x1b061a3118140000130607350f2f0000080d07130413, 0x1e0618361d340000123304350e330000100d0f0d0e15, 0x1f231b2b1e2b0000162f082f102f0000160d132b1215, 0⟩,
      ⟨0x1c0c1b0c19140000140c130c120c0000091308130513, 0x1f2c1b341e34000014330b3310330000140d130d120d, 0x22072137201700001f2d1b351e3500001c0d1b0d1915, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0x12040e08040a00000f270d350310000011130c130117, 0x13040f040a0a000007270333063300000f260d340311, 0x140510050b05000013050f050a0b000012050e09040b, 0⟩,
      ⟨0x13210f08070a00000a27032f061600000f210d2b0316, 0x122111360f0a000004270135032d00000e260c360d26, 0x14231223132300000b2304290a29000010230e2b0f23, 0⟩,
      ⟨0x160e100e080e000013270f0e0714000012120e120414, 0x162c1234130a0000082c043207320000102c0e340f2c, 0x1f201e0a1b0a00001b2718351a2d00001e271d371817, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x10220e2a0f2200000e270c370d2700000f200d2a0317, 0xb2204280a28000004260134032c00000a26032e0617, 0x1422122213220000122011370f0b000013200f09070b, 0⟩,
      ⟨0x8220424072400000421012b03230000072103250625, 0x522022a0422000002270037012700000420012a0322, 0x9250525082500000523022b04230000082304250725, 0⟩,
      ⟨0x1622122a13140000122711300f14000013120f120a14, 0x152e052e0b2e0000052c0234042c00000b2c042e0a2e, 0x1c22192a1b22000019271737182700001b20182a1a22, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x1e261d3618160000102d0e350f2d000012130e130415, 0x1b2618341a2c0000082d04330733000013260f0f0715, 0x1f211e0b1b0b0000162d1235130b0000160f100f080f, 0⟩,
      ⟨0x1b21182b1a2300000b2d042f0a2f000013130f130a15, 0x1926173618260000052d0235042d0000122611310f15, 0x1c23192b1b230000152f052f0b2f00001623122b1315, 0⟩,
      ⟨0x1f261e141b140000142d122d132d0000141310130b13, 0x1c2c19341b2c00000933053308330000142c122c132c, 0x22272037212700001c2d19351b2d00001f271e151b15, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0x190812080510000018080f37041000001713110f0217, 0x1b0413360b1000001a330a370a11000018090f360411, 0x1c051605151100001b0513370b110000190912090511, 0⟩,
      ⟨0x1b081308081000001a2f07370716000018120f310416, 0x1e08123610100000183304370f1000001d320e360e17, 0x1f251631161000001b290831132900001e2910311217, 0⟩,
      ⟨0x1c0e140e091600001b0e130e081600001912120e0516, 0x1f2e1436141000001b320b36131000001e3210361210, 0x220a1f301c10000021351b371b10000020151e371917, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x1e281030121600001d330e370e16000018130f300417, 0x1b28083013280000183204360f1100001a2e07360717, 0x1f241630161100001e091237101100001b0913090811, 0⟩,
      ⟨0x1b240b3013160000182904310f1600001a250a310a17, 0x192805301228000017330237112f0000182804300f17, 0x1c2515311625000019290531122900001b250b311317, 0⟩,
      ⟨0x1f281430141600001e121230101600001b1213300b16, 0x1c2e0936142e000019320536122e00001b2e0836132e, 0x222a1c301f2a0000203519371e170000212a1b301b17, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x20141e36191600001e331037121100001913120f0517, 0x21341b361b1100001b330b37131100001b0f130f0817, 0x220b1f311c1100001f2f1437141100001c0f140f0917, 0⟩,
      ⟨0x212b1b311b1600001b2f0837132f00001b1313310b17, 0x203419361e16000019330537122f00001e1312311017, 0x222b1c311f2b00001c2f0937142f00001f2914311417, 0⟩,
      ⟨0x22141f361c1600001f331637161600001c1316131517, 0x22341c361f3400001c331537163300001f3216361617, 0x233722372217000022351c371f35000022151f371c17, 0⟩,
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
    checkCertMeta 8824 ![5, 5, 6] ![2683, 2683, 3589] subs cert = true :=
  checkCertMeta_of_buildBinLookup 8824 ![5, 5, 6] ![2683, 2683, 3589] subs cert
    ⟨0, 0, 0, 0, 0, 0⟩ 8 ⟨0, 1, 2, 3⟩ 4
    (by decide) (by decide) (by decide) rfl (by decide) rfl (by decide) (by decide)

private theorem stars : mixedTest positive negative ![2683, 2683, 3589] 132 :=
  mixedTest_of_checkMixedTestQuad (by decide)

private theorem orbitsPart1 :
    checkOrbitsFast (8824 - 3) positive negative caps squares colors allRawVps representativesPart1 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbitsPart2 :
    checkOrbitsFast (8824 - 3) positive negative caps squares colors allRawVps representativesPart2 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbits :
    checkOrbitsFast (8824 - 3) positive negative caps squares colors allRawVps representatives = true :=
  checkOrbitsFast_append orbitsPart1 orbitsPart2

private theorem coverage0 :
    checkWitnessSlice3 5 5 6 36 2 cert.repsTree cert.colsTree 0 witnesses.b0 = true := by
  decide

private theorem coverage1 :
    checkWitnessSlice3 5 5 6 36 2 cert.repsTree cert.colsTree 1 witnesses.b1 = true := by
  decide

private theorem coverage2 :
    checkWitnessSlice3 5 5 6 36 2 cert.repsTree cert.colsTree 2 witnesses.b2 = true := by
  decide

private theorem coverage :
    checkAllPatsQuad ![5, 5, 6] 36 2 cert.repsTree cert.colsTree allRawVpsTree witnesses = true :=
  checkAllPatsQuad_three_of_slices coverage0 coverage1 coverage2

end Ramsey5_5_6

open Ramsey5_5_6 in
/-- `R(5, 5, 6) ≤ 8824` under the three-color hypotheses. -/
theorem ramsey_5_5_6_mixed (h : ThreeColorCliqueHypotheses) :
    RamseyUpperBound ![5, 5, 6] 8824 := by
  refine ramseyUpperBound_of_mixedCert (u := 2683) (v := 2683) (w := 3589) (by decide)
    ?_ (subs := subs) ?_ cert metadata (by decide) (by decide) stars orbits coverage
  · intro i
    fin_cases i
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        (ramsey_4_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_5_5_5_mixed h)
  · intro j
    fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
        (ramsey_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_5_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_5_6
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        h.threeColor3_4_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor4_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_4_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        h.threeColor4_4_5
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_5_5_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        h.threeColor3_5_6
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 2, some 0] (by decide)
        (ramsey_4_5_5_mixed h)

namespace Ramsey5_6_6

private def subs : Fin 8 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![3, 5, 6], 619)
  | ⟨1, _⟩ => (![3, 6, 6], 1314)
  | ⟨2, _⟩ => (![4, 4, 6], 938)
  | ⟨3, _⟩ => (![4, 5, 5], 1197)
  | ⟨4, _⟩ => (![4, 5, 6], 2684)
  | ⟨5, _⟩ => (![4, 6, 5], 2684)
  | ⟨6, _⟩ => (![5, 4, 6], 2684)
  | ⟨7, _⟩ => (![5, 6, 4], 2684)

private def positive : Weights :=
  ⟨⟨⟨238309985032731230208, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 10967211779134126080, 6510945197115360256, 0⟩, ⟨0, 6510945197115360256, 6510945197115360256, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 6510945197115360256, 6510945197115360256, 0⟩, ⟨0, 6510945197115360256, 10967211779134126080, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def negative : Weights :=
  ⟨⟨⟨0, 38360328825522094080, 38360328825522094080, 0⟩, ⟨38360328825522094080, 6527794618357948416, 594431236986791296, 0⟩, ⟨38360328825522094080, 594431236986791296, 6527794618357948416, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨38360328825522094080, 6527794618357948416, 594431236986791296, 0⟩, ⟨6527794618357948416, 0, 0, 0⟩, ⟨594431236986791296, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨38360328825522094080, 594431236986791296, 6527794618357948416, 0⟩, ⟨594431236986791296, 0, 0, 0⟩, ⟨6527794618357948416, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def caps : Quad (Quad (Quad (List CapNat))) :=
  ⟨⟨⟨[⟨18266194102204044, none, some 0, some 0, 1312, 1, ⟨6, 0, 0, 0⟩⟩,
        ⟨271080813057, some 0, some 0, some 1, 618, 0, ⟨3, 4, 0, 0⟩⟩], [⟨456700777102130, none, some 0, some 1, 2683, 4, ⟨2, 4, 0, 0⟩⟩,
        ⟨447289059297, some 0, some 0, some 1, 618, 0, ⟨3, 4, 0, 0⟩⟩,
        ⟨39613773862223280, none, some 1, some 1, 2683, 6, ⟨0, 6, 0, 0⟩⟩], [], []⟩,
     ⟨[], [⟨165172636890957, some 0, some 0, none, 1313, 1, ⟨3, 0, 0, 0⟩⟩,
        ⟨22232799805, none, some 0, some 1, 2682, 4, ⟨2, 4, 0, 0⟩⟩,
        ⟨13392284373, some 0, some 1, some 1, 937, 2, ⟨1, 6, 0, 0⟩⟩], [⟨4934919039676492, some 0, none, some 1, 2683, 4, ⟨1, 4, 0, 0⟩⟩,
        ⟨12091105223109076, some 0, some 1, none, 2683, 4, ⟨1, 2, 0, 0⟩⟩,
        ⟨363161278331, some 0, some 1, some 2, 1196, 3, ⟨1, 2, 4, 0⟩⟩,
        ⟨7855278335, some 0, some 2, none, 2683, 5, ⟨1, 0, 2, 0⟩⟩,
        ⟨2647499095, some 0, some 2, some 1, 1196, 3, ⟨1, 4, 2, 0⟩⟩,
        ⟨2288367790279523, some 1, some 2, some 0, 1196, 3, ⟨4, 1, 2, 0⟩⟩,
        ⟨1323749407, some 2, some 1, some 0, 1196, 3, ⟨4, 2, 1, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [⟨1515961656630027, none, some 0, some 1, 2683, 4, ⟨2, 4, 0, 0⟩⟩,
        ⟨189600531062, some 0, some 1, some 1, 937, 2, ⟨1, 6, 0, 0⟩⟩], [⟨6174824364806694, some 0, none, some 1, 2683, 4, ⟨1, 4, 0, 0⟩⟩,
        ⟨10247258823, some 1, none, some 0, 2683, 4, ⟨4, 1, 0, 0⟩⟩,
        ⟨4677924141791848, none, some 0, some 2, 2683, 5, ⟨2, 0, 4, 0⟩⟩,
        ⟨23221149681, none, some 2, some 2, 2683, 7, ⟨0, 0, 6, 0⟩⟩,
        ⟨4576548627527054, some 1, some 0, some 2, 1196, 3, ⟨2, 1, 4, 0⟩⟩], []⟩,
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
  ⟨[square 0 (-50580910) 50580910 50580909 0 11861233 (-50580910) (-11861233) 0,
     square 0 (-50580909) 50580909 (-50580910) (-34982300) 0 50580910 0 34982300,
     square 0 (-81710300) (-81710300) 81710300 0 0 81710300 0 0,
     square (-165104236) (-7171657) (-7171657) (-7171657) 32570380 8651930 (-7171657) 8651930 32570380],
    [square (-3615) (-475) (-14131) (-474) 21468 9424 (-14128) 9428 (-17084),
     square 5635219 22952714 (-3626321) 22952714 (-5147733) (-9187308) (-3626321) (-9187308) (-13075956),
     square 0 8470877 (-44022690) (-8470877) 0 35728197 44022690 (-35728197) 0,
     square 0 (-64903122) 928174 64903122 0 16531678 (-928174) (-16531678) 0,
     square (-110891307) 25418766 (-30011917) 25418766 (-26892417) 12267284 (-30011917) 12267284 51442253],
    [],
    []⟩

private def colors : List (Quad ℕ) :=
  [⟨0, 1, 2, 3⟩, ⟨0, 2, 1, 3⟩]

private def representativesPart1 : List RawPat :=
  [
    ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 2⟩,
    ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 0, 1, 1⟩, ⟨0, 0, 1, 0, 1, 2⟩,
    ⟨0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 1⟩,
    ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩, ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 0, 1⟩,
    ⟨0, 0, 1, 2, 1, 1⟩, ⟨0, 0, 1, 2, 1, 2⟩ ]

private def representativesPart2 : List RawPat :=
  [
    ⟨0, 0, 1, 2, 2, 2⟩, ⟨0, 1, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 2⟩,
    ⟨0, 1, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 2, 1⟩, ⟨0, 1, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2, 0⟩,
    ⟨0, 1, 1, 2, 2, 1⟩, ⟨0, 1, 2, 1, 2, 1⟩, ⟨0, 1, 2, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1, 1⟩,
    ⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨1, 1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 2, 2⟩,
    ⟨1, 1, 2, 2, 1, 1⟩, ⟨1, 1, 2, 2, 1, 2⟩ ]

private def representatives : List RawPat :=
  representativesPart1 ++ representativesPart2

private def witnesses : Quad (Quad (Quad (Quad ℕ))) :=
  ⟨⟨⟨⟨0x2220320012a000003220202010a0000012701070037, 0x525050403250000050104050205000003230203010b, 0x425052102250000052405050324000002230321012b, 0⟩,
      ⟨0x72e0708032e00000706060e020e0000032c020c0114, 0xd020c020a0a00000c000b02090a00000a0709070817, 0x120211020f2a0000110010020f0200000f270f000e30, 0⟩,
      ⟨0x62e0726022e00000728070e03280000022c03260134, 0x102211200f220000112212220f0a00000f200f070e37, 0xb220c20092a00000c220d220a2a000009270a270837, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0xf260f010e3100000a06090608160000032d020d0115, 0x110110030f0300000c010b03090b00000707060f020f, 0x120311030f2b00000d030c030a0b0000072f0709032f, 0⟩,
      ⟨0x112c122c0f1400000c060b0c09140000050704130213, 0x180017001610000015071407131700000c070b0d0915, 0x1a271a01192700001801170116110000112d122d0f15, 0⟩,
      ⟨0x102c11260f2c00000d0c0c0c0a140000053305120333, 0x1b271b061937000018061706161600001107100d0f0d, 0x17271827163700001d261d071c3600000c2d0d2d0a35, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x9260a26083600000f210f060e360000022d03270135, 0xc230d230a2b0000112312230f0b00000729070f0329, 0xb230c21092b0000102311210f230000062f0727022f, 0⟩,
      ⟨0xc2c0d2c0a3400001106100c0f0c0000053205130332, 0x1d271d061c37000018071707161700000d0d0c0d0a15, 0x17261826163600001b261b0719360000102d11270f2d, 0⟩,
      ⟨0xb2c0c2609340000120c110c0f340000043305270233, 0x17211821163100001a211a0719210000120d110d0f35, 0x142715271337000017201820163000000b2d0c270935, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0xf280a08033000000f040908021000000e2f08130117, 0x11040c04070a000010050b05061100000f0509090211, 0x12050d050731000011050c05070b00000f290a090331, 0⟩,
      ⟨0x112e0c08050a0000122e0b0e041600000f1209120216, 0x1802150a0c0a00001702140a0b100000160d13150917, 0x1a2a1804113000001a04170412300000192a160f0f17, 0⟩,
      ⟨0x102e0d0e0536000011280c0e051400000f2e0a120336, 0x1b2a1808110a00001b08170810100000193516130f10, 0x172a1d280c300000182a1d0a0d30000016351c330a37, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x192b160e0f160000160c1314091600000f1309130217, 0x1a051705123100001703140b0b110000122f0b0f0417, 0x1a2b1805113100001803150b0c0b0000112f0c09050b, 0⟩,
      ⟨0x1b0e170e10160000170c14140b16000010130b130617, 0x20021f0a171000001f071e1714170000170d14150b17, 0x210520051b11000020031f0b171100001b0f170f1017, 0⟩,
      ⟨0x1b34180e11140000180c15140c14000011120c120714, 0x2137200e1a160000200c1f14171600001a1317131237, 0x2037233318370000233622171d17000018351d150d37, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x16341c320a360000193416120f1100000f2f0a130337, 0x182b1d0b0d3100001b0917091011000011290c0f0515, 0x172b1d290c3100001b2b1809110b0000102f0d0f0537, 0⟩,
      ⟨0x18341d140d3600001a1217121236000011130c130715, 0x233722161d160000200d1f1517170000180d15150c15, 0x20362332183600002136200f1a1700001b35180f1115, 0⟩,
      ⟨0x17341d320c3600001a3418121136000012130d130737, 0x2031232918310000211320131b1700001a3518131137, 0x1f37223315370000203023281830000017351d330c37, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0x9280f24023000000a280f08032a000008330e330137, 0xc251125072b00000d251225071100000a290f09032b, 0xb251025063100000c241124072a000009290f250231, 0⟩,
      ⟨0xc2e1108053400000d2e100e051600000a320f0e0334, 0x1d2a180a0d1000001d08170a0c1000001c3516150a17, 0x17281b281030000018281b0a112a0000163319330f30, 0⟩,
      ⟨0xb2e120e043600000c28110e052a000009320f320236, 0x17241a241210000018241a0a11100000162f19240f37, 0x142a17220b300000152a18220c2a00001335162d0937, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x163219320f3100001c3416140a1600000a330f0f0335, 0x18291b0b112b00001d09170b0c1100000d2f100f0517, 0x17291b29103100001d2b180b0d1100000c2f11090535, 0⟩,
      ⟨0x18321a14111600001d1217140c1600000d3312330717, 0x233520101810000022131f17151700001d1317150c17, 0x203321331b370000233420111811000018331a151117, 0⟩,
      ⟨0x17321a32121600001d3418140d1600000c3311330735, 0x202f21161a370000232b201618160000182f1b151135, 0x1f35202d17370000223623261d3600001535182d0c35, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x1334162c09360000162e19250f36000009330f330237, 0x152b18230c2b000018251a0b111100000c29110f052b, 0x142b17230b31000017251a25121100000b2f120f0437, 0⟩,
      ⟨0x1534182c0c340000182e1b14113400000c3211320734, 0x223723271d370000232a2017181700001d3518150d17, 0x1f34202c17360000202e21171a36000017331a331217, 0⟩,
      ⟨0x1434172c0b360000172e1b2e103600000b3310330637, 0x1f2b202317310000202521251b310000172f1b2f1037, 0x1e371f27143700001f2a2022173000001435172d0b37, 0⟩,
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
    checkCertMeta 23834 ![5, 6, 6] ![6506, 8823, 8823] subs cert = true :=
  checkCertMeta_of_buildBinLookup 23834 ![5, 6, 6] ![6506, 8823, 8823] subs cert
    ⟨0, 0, 0, 0, 0, 0⟩ 8 ⟨0, 1, 2, 3⟩ 4
    (by decide) (by decide) (by decide) rfl (by decide) rfl (by decide) (by decide)

private theorem stars : mixedTest positive negative ![6506, 8823, 8823] 319 :=
  mixedTest_of_checkMixedTestQuad (by decide)

private theorem orbitsPart1 :
    checkOrbitsFast (23834 - 3) positive negative caps squares colors allRawVps representativesPart1 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbitsPart2 :
    checkOrbitsFast (23834 - 3) positive negative caps squares colors allRawVps representativesPart2 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbits :
    checkOrbitsFast (23834 - 3) positive negative caps squares colors allRawVps representatives = true :=
  checkOrbitsFast_append orbitsPart1 orbitsPart2

private theorem coverage0 :
    checkWitnessSlice3 5 6 6 36 2 cert.repsTree cert.colsTree 0 witnesses.b0 = true := by
  decide

private theorem coverage1 :
    checkWitnessSlice3 5 6 6 36 2 cert.repsTree cert.colsTree 1 witnesses.b1 = true := by
  decide

private theorem coverage2 :
    checkWitnessSlice3 5 6 6 36 2 cert.repsTree cert.colsTree 2 witnesses.b2 = true := by
  decide

private theorem coverage :
    checkAllPatsQuad ![5, 6, 6] 36 2 cert.repsTree cert.colsTree allRawVpsTree witnesses = true :=
  checkAllPatsQuad_three_of_slices coverage0 coverage1 coverage2

end Ramsey5_6_6

open Ramsey5_6_6 in
/-- `R(5, 6, 6) ≤ 23834` under the three-color hypotheses. -/
theorem ramsey_5_6_6_mixed (h : ThreeColorCliqueHypotheses) :
    RamseyUpperBound ![5, 6, 6] 23834 := by
  refine ramseyUpperBound_of_mixedCert (u := 6506) (v := 8823) (w := 8823) (by decide)
    ?_ (subs := subs) ?_ cert metadata (by decide) (by decide) stars orbits coverage
  · intro i
    fin_cases i
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_6_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_5_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        (ramsey_5_5_6_mixed h)
  · intro j
    fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        h.threeColor3_5_6
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_3_6_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_4_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_5_5_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide)
        (ramsey_4_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        (ramsey_4_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 2, some 0] (by decide)
        (ramsey_4_5_6_mixed h)

namespace Ramsey6_6_6

private def subs : Fin 5 → (Fin 3 → ℕ) × ℕ
  | ⟨0, _⟩ => (![4, 5, 6], 2684)
  | ⟨1, _⟩ => (![5, 5, 5], 3590)
  | ⟨2, _⟩ => (![5, 5, 6], 8824)
  | ⟨3, _⟩ => (![5, 6, 6], 23834)
  | ⟨4, _⟩ => (![6, 4, 6], 6507)

private def positive : Weights :=
  ⟨⟨⟨7088199051847904256, 0, 0, 0⟩, ⟨0, 0, 6403383127983891456, 0⟩, ⟨0, 6403383127983891456, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 6403383127983891456, 0⟩, ⟨0, 7088199051847904256, 0, 0⟩, ⟨6403383127983891456, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 6403383127983891456, 0, 0⟩, ⟨6403383127983891456, 0, 0, 0⟩, ⟨0, 0, 7088199051847904256, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def negative : Weights :=
  ⟨⟨⟨0, 3315864338173376512, 3315864338173376512, 0⟩, ⟨3315864338173376512, 3315864338173376512, 0, 0⟩, ⟨3315864338173376512, 0, 3315864338173376512, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨3315864338173376512, 3315864338173376512, 0, 0⟩, ⟨3315864338173376512, 0, 3315864338173376512, 0⟩, ⟨0, 3315864338173376512, 3315864338173376512, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨3315864338173376512, 0, 3315864338173376512, 0⟩, ⟨0, 3315864338173376512, 3315864338173376512, 0⟩, ⟨3315864338173376512, 3315864338173376512, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩

private def caps : Quad (Quad (Quad (List CapNat))) :=
  ⟨⟨⟨[⟨5993792, none, none, some 0, 23831, 3, ⟨4, 0, 0, 0⟩⟩,
        ⟨31026374946073, some 0, some 0, some 1, 2683, 0, ⟨3, 4, 0, 0⟩⟩], [⟨31026374946069, some 0, some 0, some 1, 2683, 0, ⟨3, 4, 0, 0⟩⟩,
        ⟨6678692601951437, none, some 1, some 1, 6506, 4, ⟨0, 6, 0, 0⟩⟩], [], []⟩,
     ⟨[], [], [⟨5270093674577223, some 0, none, some 1, 8823, 2, ⟨1, 4, 0, 0⟩⟩,
        ⟨4110747097085928, some 0, some 1, none, 8823, 2, ⟨1, 2, 0, 0⟩⟩,
        ⟨20684249964059, some 0, some 2, some 1, 3589, 1, ⟨1, 4, 2, 0⟩⟩,
        ⟨10342124982022, some 2, some 1, some 0, 3589, 1, ⟨4, 2, 1, 0⟩⟩], []⟩,
     ⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩⟩,
    ⟨⟨[], [], [], []⟩,
     ⟨[], [], [], []⟩,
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
  ⟨[square (-17286449) 2506995 2506995 2506995 1881566 (-903501) 2506995 (-903501) 1881566,
     square 0 769373 (-769373) (-769373) 0 (-17466071) 769373 17466071 0,
     square 0 19988422 19988422 (-19988422) 0 0 (-19988421) 0 0,
     square 0 (-23243547) 23243547 23243547 0 (-2047737) (-23243547) 2047737 0,
     square 0 (-23256277) 23256277 (-23256277) 7403147 0 23256277 0 (-7403147)],
    [],
    [],
    []⟩

private def colors : List (Quad ℕ) :=
  [⟨0, 1, 2, 3⟩, ⟨0, 2, 1, 3⟩, ⟨1, 0, 2, 3⟩, ⟨1, 2, 0, 3⟩, ⟨2, 0, 1, 3⟩, ⟨2, 1, 0, 3⟩]

private def representativesPart1 : List RawPat :=
  [
    ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 2⟩,
    ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 0, 1, 2⟩, ⟨0, 0, 1, 1, 0, 0⟩ ]

private def representativesPart2 : List RawPat :=
  [
    ⟨0, 0, 1, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1, 2⟩, ⟨0, 0, 1, 1, 2, 2⟩,
    ⟨0, 0, 1, 2, 0, 0⟩, ⟨0, 0, 1, 2, 1, 2⟩, ⟨0, 1, 2, 2, 1, 0⟩ ]

private def representatives : List RawPat :=
  representativesPart1 ++ representativesPart2

private def witnesses : Quad (Quad (Quad (Quad ℕ))) :=
  ⟨⟨⟨⟨0x2220320012a000003220202010a0000012701070037, 0x525050403250000050104050205000003230203010b, 0x425052102250000052405050324000002230321012b, 0⟩,
      ⟨0x62e0608032e000006060457020e0000032c020c0114, 0xbb70a02090a00000a00025708530000090708560717, 0x6940d920a9200000d94054b0a4900000a940a4b0c30, 0⟩,
      ⟨0x4970626022e00000628060e03280000022c03260134, 0x58b0daf0a8900000db106540a5200000a8b0a540c37, 0x2970a20089300000a220b77092a0000089609270737, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0xa950a4a0c3100000906085707160000032d020d0115, 0xd95054a0a4800000a0102560852000006070456020f, 0x6950d930a9300000bb60a03090b0000062f0609032f, 0⟩,
      ⟨0xdb7064a0a4400000a06025108490000050704130213, 0xab70370094800000c6f0157075300000a0702500848, 0x6b706710b9300000ab60371094900000db6064b0a45, 0⟩,
      ⟨0x5950da90a8f00000bb10a0c09140000053305120333, 0x5b705760b8f00000ab10376095200000d8b05540a4e, 0x3b70a700993000009b609770eb200000a2d0b700935, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x8970926073600000a8a0a550c360000022d03270135, 0xa230b76092b00000db006550a5300000629060f0329, 0x2960a2108920000058a0dae0a88000004960627022f, 0⟩,
      ⟨0xa2c0b71093400000d8a05550a4f0000053205130332, 0x9b709760eb300000ab00377095300000bb00a0d0915, 0x3b60a710992000005b605770b8e000005940da80a8e, 0⟩,
      ⟨0x2910a2608890000068a0d840a840000043305270233, 0x3b10a760989000006b106770b850000068b0d850a85, 0x1970caf0793000003b00a770988000002900a270888, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0xa970908033000000a470855021000000c2f07130117, 0xd970a04060a000005470253045300000a4608540211, 0x6970bb3063100000d960a05060b00000a9609090331, 0⟩,
      ⟨0xdb50a08050a00000647024f041600000a41084b0216, 0xab50c710a0a0000036d0155024d0000094607560846, 0x6b50ab30db30000066f036f064900000b96094b0a43, 0⟩,
      ⟨0x5970baf053600000dab0a0e051400000a9109120336, 0x5b50aaf0d89000005730373055200000b9109540a4c, 0x3b509b30a3000000a6d09750b6d000009960eb40937, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0xb97094a0a42000009470757084700000a40084a0217, 0x66e036e06480000036c0154024c00000646024e0417, 0x6b40ab20db200000ab40c700a0b00000db40a09050b, 0⟩,
      ⟨0x5650365054400000363014b02430000054102450445, 0x262016a0360000001670077014700000362014a0242, 0x4650265056100000263016b03610000056403640545, 0⟩,
      ⟨0x5ab0aa90d8f00000aab0c770a1400000d910a120614, 0x4b7026e06660000026c01740366000006680368064e, 0x2b708b30a60000008b60777096700000a62096a0b62, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x9970eb5093600000b9009550a4d00000a9009130337, 0xa6c09740b6c000005720372055300000daa0a0f0515, 0x3b409b20a31000005b40aae0d88000005960bae0537, 0⟩,
      ⟨0xa63096b0b63000006690369064f00000d900a130615, 0x8b7077609660000026d0175036700000aaa0c760a15, 0x2b608b20a61000004b6026f0667000005aa0aa80d8e, 0⟩,
      ⟨0x3ab09a90a36000006ab0aa50da5000006910ba50637, 0x2b108a90a660000047302730567000006aa0aa40da4, 0x1b707b30cb3000002b008a80a67000003aa09a80a37, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0⟩⟩⟩,
    ⟨⟨⟨0x8950a870230000009280a57032a000007330c330137, 0xa250dad062b00000b7306570611000009290a56032b, 0x2930587049300000a240dac062a000008940a860231, 0⟩,
      ⟨0xa2e0d87053400000b6f05570516000009320a510334, 0x9b50aad0bad0000097303750a1000000eb609560917, 0x3b305b3059200000a6f05750da6000009940b8c0a8c, 0⟩,
      ⟨0x28f0687043600000a280d81052a0000088b0a810236, 0x3af06af068900000a7306750d830000098b0b830a83, 0x19503ad028d00000cb10a750a2a0000079609860886, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x9950b8d0a8d00000eb709570916000009330a500335, 0xa6e05740da70000097203740a1100000b6e05560517, 0x3b205b20593000009b40aac0bac00000a2f0d860535, 0⟩,
      ⟨0xa65066b0d8d00000969036b0a1600000b6506510617, 0x8b502700aa70000077301770c7300000968036a0a17, 0x2b304b305a7000008b402710aa600000a64066a0d8c, 0⟩,
      ⟨0x3a906a9068f000009ab0aa30ba300000a330da30635, 0x2af047606a7000008ab02760aa100000a68056a0da1, 0x1b502ad03a7000007b608a609a600000cb60a6a0a35, 0⟩,
      ⟨0, 0, 0, 0⟩⟩,
     ⟨⟨0x797098708870000098a0b820a820000088a0a800237, 0xcb00a740a2b00000a7206740d8200000a290d80052b, 0x19403ac028c000003ae06ae06880000028e06860437, 0⟩,
      ⟨0xcb70a6b0a3400000a69056b0da000000a320da20634, 0x7b708a709a7000008aa02770aa0000009aa0aa20ba2, 0x1b402ac03a6000002ae047706a6000003a806a8068e, 0⟩,
      ⟨0x18b03a30283000003a505a505840000028505810485, 0x1ab02a303a1000002a504a505a1000003a405a40585, 0xb701a70187000001aa02a203a00000018a03a20282, 0⟩,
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
    checkCertMeta 70885 ![6, 6, 6] ![23833, 23833, 23833] subs cert = true :=
  checkCertMeta_of_buildBinLookup 70885 ![6, 6, 6] ![23833, 23833, 23833] subs cert
    ⟨0, 0, 0, 0, 0, 0⟩ 8 ⟨0, 1, 2, 3⟩ 4
    (by decide) (by decide) (by decide) rfl (by decide) rfl (by decide) (by decide)

private theorem stars : mixedTest positive negative ![23833, 23833, 23833] 615 :=
  mixedTest_of_checkMixedTestQuad (by decide)

private theorem orbitsPart1 :
    checkOrbitsFast (70885 - 3) positive negative caps squares colors allRawVps representativesPart1 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbitsPart2 :
    checkOrbitsFast (70885 - 3) positive negative caps squares colors allRawVps representativesPart2 = true :=
  checkOrbitsFast_of_opt (by decide)

private theorem orbits :
    checkOrbitsFast (70885 - 3) positive negative caps squares colors allRawVps representatives = true :=
  checkOrbitsFast_append orbitsPart1 orbitsPart2

private theorem coverage0 :
    checkWitnessSlice3 6 6 6 15 6 cert.repsTree cert.colsTree 0 witnesses.b0 = true := by
  decide

private theorem coverage1 :
    checkWitnessSlice3 6 6 6 15 6 cert.repsTree cert.colsTree 1 witnesses.b1 = true := by
  decide

private theorem coverage2 :
    checkWitnessSlice3 6 6 6 15 6 cert.repsTree cert.colsTree 2 witnesses.b2 = true := by
  decide

private theorem coverage :
    checkAllPatsQuad ![6, 6, 6] 15 6 cert.repsTree cert.colsTree allRawVpsTree witnesses = true :=
  checkAllPatsQuad_three_of_slices coverage0 coverage1 coverage2

end Ramsey6_6_6

open Ramsey6_6_6 in
/-- `R(6, 6, 6) ≤ 70885` under the three-color hypotheses. -/
theorem ramsey_6_6_6_mixed (h : ThreeColorCliqueHypotheses) :
    RamseyUpperBound ![6, 6, 6] 70885 := by
  refine ramseyUpperBound_of_mixedCert (u := 23833) (v := 23833) (w := 23833) (by decide)
    ?_ (subs := subs) ?_ cert metadata (by decide) (by decide) stars orbits coverage
  · intro i
    fin_cases i
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_5_6_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        (ramsey_5_6_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 2, some 0] (by decide)
        (ramsey_5_6_6_mixed h)
  · intro j
    fin_cases j
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_4_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_5_5_5_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_5_5_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide)
        (ramsey_5_6_6_mixed h)
    · exact ramseyUpperBound_of_colorCollapse ![some 1, some 0, some 2] (by decide)
        (ramsey_4_6_6_mixed h)

end TruthMines.Results.MulticolorRamsey
