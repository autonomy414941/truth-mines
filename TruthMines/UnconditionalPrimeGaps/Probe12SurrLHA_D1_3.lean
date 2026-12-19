import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_D1_2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_btenc3_p0 : List (List Int) := [
  [
    Int.negSucc 1738977067466, Int.ofNat 446356644183, Int.ofNat 3403950715158, Int.ofNat 958942370918, Int.negSucc 2719534426104, Int.negSucc 1070239420782, Int.ofNat 3132605134989, Int.ofNat 2699626049540,
    Int.negSucc 1673878425252, Int.negSucc 2780361699748, Int.ofNat 1039668387874, Int.ofNat 3625107474059, Int.ofNat 422705675700, Int.negSucc 3116018868417, Int.negSucc 3522805287454, Int.ofNat 3364051450876,
    Int.ofNat 804909868225, Int.ofNat 1112822255764, Int.negSucc 3843564062171, Int.negSucc 2303233229465, Int.ofNat 6103040475371, Int.ofNat 1472479069700, Int.negSucc 1084165448061, Int.negSucc 5307861417380,
    Int.ofNat 468791062837, Int.ofNat 2947048946706, Int.ofNat 828960379770, Int.ofNat 2330827827711, Int.negSucc 5558167752892, Int.negSucc 2945413229500, Int.ofNat 9274848660858, Int.negSucc 1255411986669,
    Int.negSucc 8857133282321, Int.ofNat 7537909650950, Int.ofNat 952895270279, Int.negSucc 5964721819579, Int.ofNat 4739031044795, Int.negSucc 1246300431617, Int.negSucc 973938974890, Int.ofNat 1391778247693,
    Int.negSucc 959619480444, Int.ofNat 471534083701, Int.negSucc 181945566968, Int.ofNat 57481447024, Int.negSucc 15205532784, Int.ofNat 3413425158, Int.negSucc 655831490, Int.ofNat 108454657,
    Int.negSucc 15499704, Int.ofNat 1922333, Int.negSucc 208632, Int.ofNat 20321, Int.negSucc 1919, Int.ofNat 207, Int.negSucc 29, Int.ofNat 4,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2979520047700, Int.negSucc 763765378303, Int.negSucc 5831448140143, Int.negSucc 1643714879776, Int.ofNat 4659373812367, Int.ofNat 1835887186241, Int.negSucc 5365468816449, Int.negSucc 4626744070802,
    Int.ofNat 2866224297917, Int.ofNat 4765401427392, Int.negSucc 1778348040646, Int.negSucc 6211407142184, Int.negSucc 728217698017, Int.ofNat 5338494084901, Int.ofNat 6034440978615, Int.negSucc 5753670819763,
    Int.negSucc 1393031768837, Int.negSucc 1898416126928, Int.ofNat 6579876210061, Int.ofNat 3947872718071, Int.negSucc 10446841970542, Int.negSucc 2526507863059, Int.ofNat 1844702668966, Int.ofNat 9101347922156,
    Int.negSucc 797524273059, Int.negSucc 5051340788278, Int.negSucc 1429497384807, Int.negSucc 3974237087033, Int.ofNat 9503599965577, Int.ofNat 5040975071626, Int.negSucc 15850104336361, Int.ofNat 2104881030930,
    Int.ofNat 15187646855376, Int.negSucc 12889968263816, Int.negSucc 1667605141898, Int.ofNat 10240154795217, Int.negSucc 8121959960857, Int.ofNat 2128480335712, Int.ofNat 1676205772542, Int.negSucc 2389389143524,
    Int.ofNat 1646417267158, Int.negSucc 808744686229, Int.ofNat 311994062983, Int.negSucc 98551457719, Int.ofNat 26066397847, Int.negSucc 5850888301, Int.ofNat 1124036298, Int.negSucc 185863834,
    Int.ofNat 26559987, Int.negSucc 3293710, Int.ofNat 357417, Int.negSucc 34805, Int.ofNat 3285, Int.negSucc 355, Int.ofNat 49, Int.negSucc 8,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1699771679565, Int.ofNat 432714515438, Int.ofNat 3324372534621, Int.ofNat 939755488298, Int.negSucc 2657473247151, Int.negSucc 1053789933090, Int.ofNat 3055381007320, Int.ofNat 2643274699184,
    Int.negSucc 1629901433811, Int.negSucc 2723349461311, Int.ofNat 1005606167269, Int.ofNat 3544227032626, Int.ofNat 427248215691, Int.negSucc 3044304210814, Int.negSucc 3438238167493, Int.ofNat 3251929507166,
    Int.ofNat 836232976082, Int.ofNat 1058322094263, Int.negSucc 3737045079877, Int.negSucc 2256810724785, Int.ofNat 5929913380938, Int.ofNat 1452385009757, Int.negSucc 1014354625806, Int.negSucc 5212756881543,
    Int.ofNat 437903655731, Int.ofNat 2887453972592, Int.ofNat 843040540896, Int.ofNat 2209340971136, Int.negSucc 5362911757772, Int.negSucc 2859279777620, Int.ofNat 8919613252603, Int.negSucc 1063309812938,
    Int.negSucc 8700473617556, Int.ofNat 7278357814775, Int.ofNat 1055359756881, Int.negSucc 5902503432442, Int.ofNat 4640133120538, Int.negSucc 1193754842046, Int.negSucc 978520527421, Int.ofNat 1377256288110,
    Int.negSucc 945895411994, Int.ofNat 463849102709, Int.negSucc 178741994537, Int.ofNat 56413418549, Int.negSucc 14911089753, Int.ofNat 3345035508, Int.negSucc 642293696, Int.ofNat 106153123,
    Int.negSucc 15161626, Int.ofNat 1879120, Int.negSucc 203756, Int.ofNat 19816, Int.negSucc 1866, Int.ofNat 200, Int.negSucc 28, Int.ofNat 4,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 173771561165, Int.negSucc 38037669660, Int.negSucc 334884078199, Int.negSucc 100293541011, Int.ofNat 270344749023, Int.ofNat 121084587018, Int.negSucc 300856467422, Int.negSucc 278081795844,
    Int.ofNat 155751730640, Int.ofNat 288284737980, Int.negSucc 84310626801, Int.negSucc 363823444711, Int.negSucc 68202964516, Int.ofNat 308720511254, Int.ofNat 342480510249, Int.negSucc 269092750156,
    Int.negSucc 171972828128, Int.negSucc 56608550922, Int.ofNat 347273110040, Int.ofNat 240139952428, Int.negSucc 543677002342, Int.negSucc 172480077195, Int.ofNat 25932805477, Int.ofNat 574754577559,
    Int.negSucc 8828940473, Int.negSucc 307124457844, Int.negSucc 143875258070, Int.negSucc 104787582765, Int.ofNat 425309627955, Int.ofNat 258900130528, Int.negSucc 657691815607, Int.negSucc 177060905790,
    Int.ofNat 965325894630, Int.negSucc 588752557151, Int.negSucc 323515704402, Int.ofNat 729389372026, Int.negSucc 488428291464, Int.ofNat 79625847541, Int.ofNat 146178047819, Int.negSucc 170130279387,
    Int.ofNat 110473570277, Int.negSucc 52551367655, Int.ofNat 19838759687, Int.negSucc 6164602172, Int.ofNat 1608774177, Int.negSucc 356928209, Int.ofNat 67845292, Int.negSucc 11104019,
    Int.ofNat 1570086, Int.negSucc 192371, Int.ofNat 20536, Int.negSucc 1945, Int.ofNat 173, Int.negSucc 17, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1013632483118, Int.negSucc 268940417347, Int.negSucc 1991300445749, Int.negSucc 552971242796, Int.ofNat 1587163926092, Int.ofNat 604832266195, Int.negSucc 1842386975594, Int.negSucc 1562387504393,
    Int.ofNat 991222999552, Int.ofNat 1606575210463, Int.negSucc 632377511687, Int.negSucc 2110882274071, Int.negSucc 211378763130, Int.ofNat 1819749841422, Int.ofNat 2066416882243, Int.negSucc 2051681313565,
    Int.negSucc 344968564629, Int.negSucc 723229407606, Int.ofNat 2290572531362, Int.ofNat 1329253837212, Int.negSucc 3647910645415, Int.negSucc 821512442656, Int.ofNat 740037610342, Int.ofNat 3036414528980,
    Int.negSucc 325994531551, Int.negSucc 1700378351253, Int.negSucc 399829295020, Int.negSucc 1533485765271, Int.ofNat 3417804168143, Int.ofNat 1762055623809, Int.negSucc 5767559669769, Int.ofNat 1140150327488,
    Int.ofNat 5052414145210, Int.negSucc 4613374088463, Int.negSucc 248720592058, Int.ofNat 3296967443423, Int.negSucc 2741770729890, Int.ofNat 786518247027, Int.ofNat 502121684801, Int.negSucc 769510637066,
    Int.ofNat 539733593398, Int.negSucc 267537841830, Int.ofNat 103820802068, Int.negSucc 32938073108, Int.ofNat 8742563248, Int.negSucc 1968246507, Int.ofNat 379148368, Int.negSucc 62854685,
    Int.ofNat 9005388, Int.negSucc 1120035, Int.ofNat 122013, Int.negSucc 11957, Int.ofNat 1142, Int.negSucc 125, Int.ofNat 17, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1502095415718, Int.ofNat 395035619167, Int.ofNat 2948291947714, Int.ofNat 821785396718, Int.negSucc 2351389063602, Int.negSucc 903644517185, Int.ofNat 2723969703463, Int.ofNat 2319569375101,
    Int.negSucc 1462986803576, Int.negSucc 2386154434522, Int.ofNat 927009949345, Int.ofNat 3128854364045, Int.ofNat 326567821357, Int.negSucc 2695086587898, Int.negSucc 3057539855812, Int.ofNat 3006566519305,
    Int.ofNat 556853633067, Int.ofNat 1045460370805, Int.negSucc 3376711265782, Int.negSucc 1974775950590, Int.ofNat 5373227415212, Int.ofNat 1226885301201, Int.negSucc 1049996799045, Int.negSucc 4525899069839,
    Int.ofNat 466157674964, Int.ofNat 2524936144806, Int.ofNat 622951725530, Int.ofNat 2209467722964, Int.negSucc 5001863633665, Int.negSucc 2588711666423, Int.ofNat 8405646272391, Int.negSucc 1534348584985,
    Int.negSucc 7525243842342, Int.ofNat 6748366160578, Int.ofNat 487927899832, Int.negSucc 4954448273064, Int.ofNat 4069882139080, Int.negSucc 1141639144093, Int.negSucc 769706480314, Int.ofNat 1156521789686,
    Int.negSucc 807400944196, Int.ofNat 399275343501, Int.negSucc 154707082966, Int.ofNat 49027213769, Int.negSucc 13001353179, Int.ofNat 2924810816, Int.negSucc 563027000, Int.ofNat 93276865,
    Int.negSucc 13355176, Int.ofNat 1659783, Int.negSucc 180628, Int.ofNat 17671, Int.negSucc 1682, Int.ofNat 184, Int.negSucc 26, Int.ofNat 4,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1288331873033, Int.negSucc 339461083973, Int.negSucc 2529662341165, Int.negSucc 704291826295, Int.ofNat 2017183863164, Int.ofNat 773229190121, Int.negSucc 2338036055228, Int.negSucc 1988301346453,
    Int.ofNat 1256437087998, Int.ofNat 2045121620326, Int.negSucc 797743526453, Int.negSucc 2683233835181, Int.negSucc 276423821037, Int.ofNat 2311412169930, Int.ofNat 2624276593547, Int.negSucc 2589562398988,
    Int.negSucc 461636620501, Int.negSucc 908357772908, Int.ofNat 2904315919026, Int.ofNat 1691553318761, Int.negSucc 4620339326997, Int.negSucc 1041689400881, Int.ofNat 903215527808, Int.ofNat 3882907253633,
    Int.negSucc 411011619604, Int.negSucc 2160280711099, Int.negSucc 524495190744, Int.negSucc 1918642882538, Int.ofNat 4316503194134, Int.ofNat 2215861028083, Int.negSucc 7240134451979, Int.ofNat 1358252654856,
    Int.ofNat 6436507592260, Int.negSucc 5802994547759, Int.negSucc 391224336516, Int.ofNat 4231262902092, Int.negSucc 3486991469026, Int.ofNat 983659472208, Int.ofNat 654479611349, Int.negSucc 988121379043,
    Int.ofNat 690647476627, Int.negSucc 341746162990, Int.ofNat 132469397777, Int.negSucc 41992594246, Int.ofNat 11138561982, Int.negSucc 2506272086, Int.ofNat 482547764, Int.negSucc 79957778,
    Int.ofNat 11450140, Int.negSucc 1423278, Int.ofNat 154920, Int.negSucc 15160, Int.ofNat 1443, Int.negSucc 157, Int.ofNat 22, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 663964310472, Int.ofNat 177679210091, Int.ofNat 1306637152157, Int.ofNat 360899988553, Int.negSucc 1040679241928, Int.negSucc 391833516164, Int.ofNat 1210934410782, Int.ofNat 1020595247813,
    Int.negSucc 653238037966, Int.negSucc 1048843627710, Int.ofNat 420595397659, Int.ofNat 1381830168750, Int.ofNat 129659694082, Int.negSucc 1191574822358, Int.negSucc 1358106768137, Int.ofNat 1370202978907,
    Int.ofNat 187093019286, Int.ofNat 502543793600, Int.negSucc 1520730858630, Int.negSucc 864781946250, Int.ofNat 2417319719866, Int.ofNat 512539776652, Int.negSucc 490449588464, Int.negSucc 1992307219798,
    Int.ofNat 241460655288, Int.ofNat 1099668558349, Int.ofNat 239201161449, Int.ofNat 1061162901426, Int.negSucc 2303024092964, Int.negSucc 1142014962925, Int.ofNat 3849807499769, Int.negSucc 847306224996,
    Int.negSucc 3266197483326, Int.ofNat 3056503177037, Int.ofNat 98625971505, Int.negSucc 2116550616761, Int.ofNat 1786917154752, Int.negSucc 525657291621, Int.negSucc 315493947043, Int.ofNat 495029545172,
    Int.negSucc 349153809909, Int.ofNat 173565280004, Int.negSucc 67480307738, Int.ofNat 21438685159, Int.negSucc 5696765077, Int.ofNat 1283770031, Int.negSucc 247509513, Int.ofNat 41065005,
    Int.negSucc 5888186, Int.ofNat 732937, Int.negSucc 79915, Int.ofNat 7839, Int.negSucc 749, Int.ofNat 82, Int.negSucc 11, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc3_p1 : List (List Int) := [
  [
    Int.ofNat 20075210598, Int.negSucc 10798101309, Int.negSucc 45204477037, Int.negSucc 6806890326, Int.ofNat 33555171838, Int.negSucc 1295437237, Int.negSucc 48365907921, Int.negSucc 22758006042,
    Int.ofNat 30961293539, Int.ofNat 21570919404, Int.negSucc 31338305230, Int.negSucc 39784636376, Int.ofNat 21219927897, Int.ofNat 36753945501, Int.ofNat 52077209733, Int.negSucc 111248599352,
    Int.ofNat 93896833659, Int.negSucc 82501330920, Int.ofNat 93075522387, Int.ofNat 11768045882, Int.negSucc 142653698200, Int.ofNat 30052895617, Int.ofNat 66093983188, Int.ofNat 41385399601,
    Int.negSucc 64986177629, Int.negSucc 5765312475, Int.ofNat 52341125312, Int.negSucc 172393360560, Int.ofNat 222002338009, Int.ofNat 35778162922, Int.negSucc 349226606554, Int.ofNat 313923325963,
    Int.ofNat 88656684, Int.negSucc 222694909915, Int.ofNat 199547372597, Int.negSucc 61660148828, Int.negSucc 34408388184, Int.ofNat 52876078274, Int.negSucc 33388167277, Int.ofNat 12983367526,
    Int.negSucc 2768734786, Int.negSucc 223433211, Int.ofNat 490478991, Int.negSucc 250491618, Int.ofNat 86715993, Int.negSucc 23409822, Int.ofNat 5182650, Int.negSucc 964692,
    Int.ofNat 153360, Int.negSucc 21119, Int.ofNat 2575, Int.negSucc 291, Int.ofNat 33, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 356229448012, Int.negSucc 87023534667, Int.negSucc 692349161690, Int.negSucc 199941580648, Int.ofNat 555153316900, Int.ofNat 230354703699, Int.negSucc 631721946420, Int.negSucc 559992967047,
    Int.ofNat 333331726954, Int.ofNat 578279007192, Int.negSucc 197160147748, Int.negSucc 744451168824, Int.negSucc 108017803071, Int.ofNat 638270916994, Int.ofNat 711753495224, Int.negSucc 628186965212,
    Int.negSucc 253108484895, Int.negSucc 165981865736, Int.ofNat 742977516072, Int.ofNat 487061919220, Int.negSucc 1191837715608, Int.negSucc 343531572348, Int.ofNat 184080883391, Int.ofNat 1097871393272,
    Int.negSucc 40476402090, Int.negSucc 633845713445, Int.negSucc 217695175854, Int.negSucc 355716909309, Int.ofNat 1002705839134, Int.ofNat 611717715000, Int.negSucc 1711169024851, Int.ofNat 15142470312,
    Int.ofNat 1903058908366, Int.negSucc 1441466246095, Int.negSucc 361671043484, Int.ofNat 1327225690136, Int.negSucc 988683417065, Int.ofNat 225639805683, Int.ofNat 234743291292, Int.negSucc 308231184477,
    Int.ofNat 207656965114, Int.negSucc 100786296368, Int.ofNat 38568747630, Int.negSucc 12108905214, Int.ofNat 3186847273, Int.negSucc 712248912, Int.ofNat 136297913, Int.negSucc 22453258,
    Int.ofNat 3196495, Int.negSucc 394778, Int.ofNat 42627, Int.negSucc 4122, Int.ofNat 385, Int.negSucc 41, Int.ofNat 5, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 386448964862, Int.ofNat 95558179624, Int.ofNat 752306681224, Int.ofNat 216081822074, Int.negSucc 602679439907, Int.negSucc 247159488078, Int.ofNat 687795186379, Int.ofNat 605845813535,
    Int.negSucc 363968604535, Int.negSucc 625265037054, Int.ofNat 217784799693, Int.ofNat 807224075297, Int.ofNat 111898195807, Int.negSucc 692719492649, Int.negSucc 774339667945, Int.ofNat 695819539655,
    Int.ofNat 254535733017, Int.ofNat 192924801432, Int.negSucc 814412398254, Int.negSucc 526994792443, Int.ofNat 1309266866808, Int.ofNat 361976812691, Int.negSucc 210181094431, Int.negSucc 1186702228600,
    Int.ofNat 54409420731, Int.ofNat 684708459445, Int.ofNat 221189722886, Int.ofNat 416415085874, Int.negSucc 1119422505992, Int.negSucc 665862605072, Int.ofNat 1908357157566, Int.negSucc 79236383537,
    Int.negSucc 2043890131631, Int.ofNat 1592954321626, Int.ofNat 347968519875, Int.negSucc 1412584682616, Int.ofNat 1068487204819, Int.negSucc 252945453301, Int.negSucc 245284898052, Int.ofNat 328301431431,
    Int.negSucc 222382048755, Int.ofNat 108247665520, Int.negSucc 41505043167, Int.ofNat 13049996808, Int.negSucc 3438648878, Int.ofNat 769320703, Int.negSucc 147357252, Int.ofNat 24296774,
    Int.negSucc 3462052, Int.ofNat 427998, Int.negSucc 46272, Int.ofNat 4483, Int.negSucc 420, Int.ofNat 45, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 175646254960, Int.negSucc 41957986515, Int.negSucc 340400710972, Int.negSucc 99423050792, Int.ofNat 273328472171, Int.ofNat 116019496730, Int.negSucc 309381951960, Int.negSucc 277699540637,
    Int.ofNat 162330799744, Int.ofNat 287110784790, Int.negSucc 93805806277, Int.negSucc 367521438366, Int.negSucc 57822088791, Int.ofNat 314935190342, Int.ofNat 348689721188, Int.negSucc 296290043654,
    Int.negSucc 144928526538, Int.negSucc 66617929352, Int.ofNat 354330985367, Int.ofNat 246516690504, Int.negSucc 578878144904, Int.negSucc 175232476817, Int.ofNat 80998244877, Int.ofNat 543810571715,
    Int.negSucc 5661548449, Int.negSucc 324140501445, Int.negSucc 112571784744, Int.negSucc 152185488579, Int.ofNat 465754708211, Int.ofNat 306138245358, Int.negSucc 808717879996, Int.negSucc 39755658467,
    Int.ofNat 956670379083, Int.negSucc 691458672442, Int.negSucc 210805887197, Int.ofNat 675312903681, Int.negSucc 491210829745, Int.ofNat 105482532396, Int.ofNat 122705881993, Int.negSucc 156573434552,
    Int.ofNat 104596176350, Int.negSucc 50530547655, Int.ofNat 19275499455, Int.negSucc 6036845572, Int.ofNat 1585554670, Int.negSucc 353729786, Int.ofNat 67578021, Int.negSucc 11114508,
    Int.ofNat 1579641, Int.negSucc 194731, Int.ofNat 20979, Int.negSucc 2022, Int.ofNat 188, Int.negSucc 20, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 95473945794, Int.negSucc 27165147173, Int.negSucc 189575522960, Int.negSucc 50515873915, Int.ofNat 150324168018, Int.ofNat 52234852034, Int.negSucc 177704246537, Int.negSucc 144115702686,
    Int.ofNat 97373334403, Int.ofNat 147518190941, Int.negSucc 66246210449, Int.negSucc 197960623419, Int.negSucc 10902333551, Int.ofNat 171090647628, Int.ofNat 199027862462, Int.negSucc 219583785438,
    Int.ofNat 6518273650, Int.negSucc 97000687578, Int.ofNat 237723793079, Int.ofNat 115094433535, Int.negSucc 364208723511, Int.negSucc 62474220584, Int.ofNat 86533121511, Int.ofNat 282178672631,
    Int.negSucc 57619395108, Int.negSucc 141049946593, Int.negSucc 23130173362, Int.negSucc 193145977478, Int.ofNat 379696927691, Int.ofNat 158144032436, Int.negSucc 615723465699, Int.ofNat 204092506456,
    Int.ofNat 438464382837, Int.negSucc 473720416259, Int.ofNat 42519469422, Int.ofNat 268114303013, Int.negSucc 250634885918, Int.ofNat 85700953440, Int.ofNat 33255532812, Int.negSucc 63209364410,
    Int.ofNat 46381244980, Int.negSucc 23509809436, Int.ofNat 9255700940, Int.negSucc 2967848776, Int.ofNat 794491711, Int.negSucc 180176484, Int.ofNat 34936804, Int.negSucc 5827985,
    Int.ofNat 840219, Int.negSucc 105202, Int.ofNat 11550, Int.negSucc 1143, Int.ofNat 110, Int.negSucc 12, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 281982514092, Int.ofNat 74492717869, Int.ofNat 553932155422, Int.ofNat 153857028264, Int.negSucc 441672113821, Int.negSucc 168547398934, Int.ofNat 512292838517, Int.ofNat 434657511666,
    Int.negSucc 275559543164, Int.negSucc 446966541664, Int.ofNat 175557827190, Int.ofNat 587070224164, Int.ofNat 59236181306, Int.negSucc 505483515497, Int.negSucc 575295385719, Int.ofNat 571359615876,
    Int.ofNat 93332210222, Int.ofNat 206065916944, Int.negSucc 642249617038, Int.negSucc 365329872943, Int.ofNat 1010980348136, Int.ofNat 227263424268, Int.negSucc 199412370308, Int.negSucc 851049265642,
    Int.ofNat 97894185007, Int.ofNat 463732741411, Int.ofNat 117663800397, Int.ofNat 425398395585, Int.negSucc 954749842901, Int.negSucc 478484659821, Int.ofNat 1587447804724, Int.negSucc 306210234810,
    Int.negSucc 1402376791665, Int.ofNat 1270717455751, Int.ofNat 80818115882, Int.negSucc 921960159953, Int.ofNat 761808202366, Int.negSucc 215863028399, Int.negSucc 142168760885, Int.ofNat 215471625622,
    Int.negSucc 150754484554, Int.ofNat 74637660386, Int.negSucc 28942791997, Int.ofNat 9177711035, Int.negSucc 2435059783, Int.ofNat 548047593, Int.negSucc 105544731, Int.ofNat 17493006,
    Int.negSucc 2505687, Int.ofNat 311546, Int.negSucc 33919, Int.ofNat 3319, Int.negSucc 315, Int.ofNat 34, Int.negSucc 4, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 330929986488, Int.negSucc 86451244566, Int.negSucc 649081070639, Int.negSucc 181358666123, Int.ofNat 517950102223, Int.ofNat 200223102115, Int.negSucc 599097340777, Int.negSucc 511637581282,
    Int.ofNat 321358681533, Int.ofNat 526467024300, Int.negSucc 202630162879, Int.negSucc 689384461464, Int.negSucc 74089306792, Int.ofNat 593270576517, Int.ofNat 673028948110, Int.negSucc 657459597525,
    Int.negSucc 128655000852, Int.negSucc 228103325132, Int.ofNat 743433793724, Int.ofNat 433265648560, Int.negSucc 1175806786347, Int.negSucc 273688133419, Int.ofNat 224377089637, Int.ofNat 1001801624495,
    Int.negSucc 102505130044, Int.negSucc 552568843110, Int.negSucc 146061470472, Int.negSucc 474936139868, Int.ofNat 1092347656801, Int.ofNat 563638594650, Int.negSucc 1824289947556, Int.ofNat 309539487125,
    Int.ofNat 1663894862795, Int.negSucc 1469743351244, Int.negSucc 129539713120, Int.ofNat 1103878691624, Int.negSucc 897677720772, Int.ofNat 247068338043, Int.ofNat 174241285779, Int.negSucc 257717616749,
    Int.ofNat 179239990747, Int.negSucc 88468884519, Int.ofNat 34237033578, Int.negSucc 10840144169, Int.ofNat 2872630105, Int.negSucc 645849795, Int.ofNat 124261139, Int.negSucc 20576315,
    Int.ofNat 2944627, Int.negSucc 365756, Int.ofNat 39773, Int.negSucc 3885, Int.ofNat 368, Int.negSucc 40, Int.ofNat 5, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 271744729903, Int.ofNat 70683324036, Int.ofNat 532685072404, Int.ofNat 149176724147, Int.negSucc 425196743374, Int.negSucc 165176126397, Int.ofNat 491287658081, Int.ofNat 420617510757,
    Int.negSucc 263248213576, Int.negSucc 432916069596, Int.ofNat 165322137408, Int.ofNat 566221285469, Int.ofNat 62271776042, Int.negSucc 487187573391, Int.negSucc 551990052241, Int.ofNat 535762923696,
    Int.ofNat 111680764627, Int.ofNat 182939730432, Int.negSucc 607156029734, Int.negSucc 357316317541, Int.ofNat 962332802982, Int.ofNat 226772976075, Int.negSucc 181115485714, Int.negSucc 823624882599,
    Int.ofNat 80218289810, Int.ofNat 456550596605, Int.ofNat 122235353005, Int.ofNat 382509362355, Int.negSucc 888214482168, Int.negSucc 463558792457, Int.ofNat 1486061311796, Int.negSucc 238728968585,
    Int.negSucc 1371935145830, Int.ofNat 1200196184430, Int.ofNat 117153061685, Int.negSucc 913257555597, Int.ofNat 738260320768, Int.negSucc 200930441300, Int.negSucc 145381231635, Int.ofNat 213134041757,
    Int.negSucc 147905066375, Int.ofNat 72919086867, Int.negSucc 28197979959, Int.ofNat 8922991609, Int.negSucc 2363496177, Int.ofNat 531170344, Int.negSucc 102159855, Int.ofNat 16910710,
    Int.negSucc 2419200, Int.ofNat 300376, Int.negSucc 32648, Int.ofNat 3187, Int.negSucc 302, Int.ofNat 32, Int.negSucc 4, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc3_p2 : List (List Int) := [
  [
    Int.ofNat 169388509844, Int.negSucc 43948681813, Int.negSucc 331930886838, Int.negSucc 93080981107, Int.ofNat 264997027331, Int.ofNat 103237796555, Int.negSucc 305997625531, Int.negSucc 262363932302,
    Int.ofNat 163861627828, Int.ofNat 270074518179, Int.negSucc 102663374618, Int.negSucc 352995275338, Int.negSucc 39335692215, Int.ofNat 303695437779, Int.ofNat 343828439593, Int.negSucc 332457070716,
    Int.negSucc 71837002197, Int.negSucc 112398380287, Int.ofNat 377198863338, Int.ofNat 223355364348, Int.negSucc 598777788057, Int.negSucc 142038182824, Int.ofNat 111739984969, Int.ofNat 513746832356,
    Int.negSucc 48505465603, Int.negSucc 285721598880, Int.negSucc 76919891529, Int.negSucc 235767989223, Int.ofNat 550469056952, Int.ofNat 289292546297, Int.negSucc 922106986758, Int.ofNat 143303192179,
    Int.ofNat 857214308843, Int.negSucc 745772443486, Int.negSucc 76859773798, Int.ofNat 571697896264, Int.negSucc 460594646759, Int.ofNat 124555390604, Int.ofNat 91441960119, Int.negSucc 133392668583,
    Int.ofNat 92452427653, Int.negSucc 45550557676, Int.ofNat 17606903502, Int.negSucc 5569735133, Int.ofNat 1474905295, Int.negSucc 331393204, Int.ofNat 63723445, Int.negSucc 10546141,
    Int.ofNat 1508394, Int.negSucc 187245, Int.ofNat 20346, Int.negSucc 1985, Int.ofNat 188, Int.negSucc 20, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 78855569737, Int.ofNat 20405168409, Int.ofNat 154464579662, Int.ofNat 43380774628, Int.negSucc 123338922172, Int.negSucc 48203311294, Int.ofNat 142326790397, Int.ofNat 122231919194,
    Int.negSucc 76162488539, Int.negSucc 125844662431, Int.ofNat 47591996824, Int.ofNat 164357794273, Int.ofNat 18582192697, Int.negSucc 141395541842, Int.negSucc 159926130854, Int.ofNat 153964259963,
    Int.ofNat 34651199946, Int.ofNat 51402458521, Int.negSucc 174874482138, Int.negSucc 104350493997, Int.ofNat 278200124490, Int.ofNat 66528728814, Int.negSucc 51508204019, Int.negSucc 239260010953,
    Int.ofNat 21701781425, Int.ofNat 133707052587, Int.ofNat 36143497738, Int.ofNat 108335103624, Int.negSucc 254506112661, Int.negSucc 134998805889, Int.ofNat 427229007598, Int.negSucc 63903769024,
    Int.negSucc 400192261639, Int.ofNat 346086437271, Int.ofNat 37679559277, Int.negSucc 267380912743, Int.ofNat 214652822825, Int.negSucc 57653480239, Int.negSucc 42974743662, Int.ofNat 62367628089,
    Int.negSucc 43169224230, Int.ofNat 21254473549, Int.negSucc 8211831341, Int.ofNat 2596813500, Int.negSucc 687459177, Int.ofNat 154425514, Int.negSucc 29687691, Int.ofNat 4912201,
    Int.negSucc 702427, Int.ofNat 87175, Int.negSucc 9470, Int.ofNat 923, Int.negSucc 87, Int.ofNat 9, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24186422207, Int.negSucc 6220689313, Int.negSucc 47329856426, Int.negSucc 13342629015, Int.ofNat 37808194330, Int.ofNat 14892348819, Int.negSucc 43559411628, Int.negSucc 37562930516,
    Int.ofNat 23268492840, Int.ofNat 38688815628, Int.negSucc 14444884810, Int.negSucc 50434812577, Int.negSucc 5905842855, Int.ofNat 43389445254, Int.ofNat 48940054319, Int.negSucc 46586996655,
    Int.negSucc 11602570953, Int.negSucc 14992096768, Int.ofNat 53023244222, Int.ofNat 32329352339, Int.negSucc 84913033561, Int.negSucc 20775571969, Int.ofNat 15507677880, Int.ofNat 73366475988,
    Int.negSucc 5887716117, Int.negSucc 41635108060, Int.negSucc 11309756849, Int.negSucc 32097988227, Int.ofNat 76622017977, Int.ofNat 41800392705, Int.negSucc 129623217281, Int.ofNat 17502957054,
    Int.ofNat 123688246564, Int.negSucc 105445246255, Int.negSucc 12915461957, Int.ofNat 82932083826, Int.negSucc 66034475000, Int.ofNat 17459482151, Int.ofNat 13470359562, Int.negSucc 19324453801,
    Int.ofNat 13335780773, Int.negSucc 6555471036, Int.ofNat 2530048082, Int.negSucc 799421341, Int.ofNat 211490347, Int.negSucc 47479714, Int.ofNat 9122868, Int.negSucc 1508709,
    Int.ofNat 215626, Int.negSucc 26745, Int.ofNat 2903, Int.negSucc 283, Int.ofNat 26, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2367035421, Int.ofNat 585617432, Int.ofNat 4601562584, Int.ofNat 1330874988, Int.negSucc 3684762751, Int.negSucc 1527433371, Int.ofNat 4201977237, Int.ofNat 3724668598,
    Int.negSucc 2217620711, Int.negSucc 3846723020, Int.ofNat 1314681797, Int.ofNat 4952802509, Int.ofNat 711887326, Int.negSucc 4266874699, Int.negSucc 4711308623, Int.ofNat 4130009599,
    Int.ofNat 1808514557, Int.ofNat 907165150, Int.negSucc 4729612941, Int.negSucc 3432004876, Int.ofNat 8089281668, Int.ofNat 2260584494, Int.negSucc 1351809328, Int.negSucc 7129596367,
    Int.ofNat 1310685, Int.ofNat 4590224649, Int.ofNat 1173138777, Int.ofNat 2423115422, Int.negSucc 6522992072, Int.negSucc 4448177848, Int.ofNat 11898947095, Int.negSucc 429179501,
    Int.negSucc 12743944880, Int.ofNat 9953593824, Int.ofNat 2065492519, Int.negSucc 8683559789, Int.ofNat 6597797260, Int.negSucc 1583487210, Int.negSucc 1489655120, Int.ofNat 2008868869,
    Int.negSucc 1362941869, Int.ofNat 663817543, Int.negSucc 254577529, Int.ofNat 80045499, Int.negSucc 21089756, Int.ofNat 4717498, Int.negSucc 903370, Int.ofNat 148904,
    Int.negSucc 21210, Int.ofNat 2621, Int.negSucc 283, Int.ofNat 27, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1234865166, Int.ofNat 309977027, Int.ofNat 2403849607, Int.ofNat 685545680, Int.negSucc 1925384360, Int.negSucc 780180374, Int.ofNat 2203256693, Int.ofNat 1929205239,
    Int.negSucc 1168457811, Int.negSucc 1989551113, Int.ofNat 707188805, Int.ofNat 2577534215, Int.ofNat 344544427, Int.negSucc 2210766792, Int.negSucc 2481083874, Int.ofNat 2264237181,
    Int.ofNat 744003175, Int.ofNat 681403880, Int.negSucc 2675859450, Int.negSucc 1601777727, Int.ofNat 4114281181, Int.ofNat 1248661130, Int.negSucc 789011987, Int.negSucc 3736707585,
    Int.ofNat 234986884, Int.ofNat 2061183454, Int.ofNat 807998670, Int.ofNat 1304971707, Int.negSucc 3605452493, Int.negSucc 2109773023, Int.ofNat 6126710137, Int.negSucc 296071934,
    Int.negSucc 6528759157, Int.ofNat 5136827988, Int.ofNat 1055257204, Int.negSucc 4483625364, Int.ofNat 3414984784, Int.negSucc 823696476, Int.negSucc 768703176, Int.ofNat 1039854162,
    Int.negSucc 706432113, Int.ofNat 344413251, Int.negSucc 132204249, Int.ofNat 41604865, Int.negSucc 10971515, Int.ofNat 2456496, Int.negSucc 470887, Int.ofNat 77706,
    Int.negSucc 11083, Int.ofNat 1371, Int.negSucc 148, Int.ofNat 14, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 393784977, Int.ofNat 144452568, Int.ofNat 836651333, Int.ofNat 174479964, Int.negSucc 647903934, Int.negSucc 110676557, Int.ofNat 830802928, Int.ofNat 522696590,
    Int.negSucc 496763621, Int.negSucc 519277478, Int.ofNat 426425405, Int.ofNat 791112557, Int.negSucc 167053119, Int.negSucc 678410983, Int.negSucc 943824904, Int.ofNat 1579004718,
    Int.negSucc 1063176359, Int.ofNat 1234751411, Int.negSucc 1615499976, Int.negSucc 199432734, Int.ofNat 2069805208, Int.negSucc 350790757, Int.negSucc 416644909, Int.negSucc 1351704713,
    Int.ofNat 1097480434, Int.negSucc 15176768, Int.negSucc 278609712, Int.ofNat 2144098711, Int.negSucc 3230338098, Int.negSucc 103451556, Int.ofNat 3954743490, Int.negSucc 3088088757,
    Int.negSucc 684164228, Int.ofNat 2557289618, Int.negSucc 1530889509, Int.negSucc 138773642, Int.ofNat 794161546, Int.negSucc 555187271, Int.ofNat 145937775, Int.ofNat 65033411,
    Int.negSucc 94700327, Int.ofNat 59596860, Int.negSucc 26397257, Int.ofNat 9157411, Int.negSucc 2600110, Int.ofNat 618373, Int.negSucc 124889, Int.ofNat 21611,
    Int.negSucc 3224, Int.ofNat 417, Int.negSucc 47, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1116528694, Int.negSucc 336132124, Int.negSucc 2263535372, Int.negSucc 560999354, Int.ofNat 1786706670, Int.ofNat 527232864, Int.negSucc 2156378647, Int.negSucc 1622029639,
    Int.ofNat 1216322492, Int.ofNat 1646800072, Int.negSucc 898296078, Int.negSucc 2287344930, Int.ofNat 45222371, Int.ofNat 1951298849, Int.ofNat 2450565720, Int.negSucc 3182465477,
    Int.ofNat 1080829163, Int.negSucc 2037810049, Int.ofNat 3517986849, Int.ofNat 937284975, Int.negSucc 4605786183, Int.negSucc 183542763, Int.ofNat 877392960, Int.ofNat 3661350720,
    Int.negSucc 1676262929, Int.negSucc 788548285, Int.negSucc 187089628, Int.negSucc 3380798107, Int.ofNat 6023365790, Int.ofNat 977253030, Int.negSucc 7865496520, Int.ofNat 3978995132,
    Int.ofNat 4046307522, Int.negSucc 5650936873, Int.ofNat 1298274499, Int.ofNat 2448865450, Int.negSucc 2692477269, Int.ofNat 1082770399, Int.ofNat 222639796, Int.negSucc 614046824,
    Int.ofNat 477841099, Int.negSucc 249218258, Int.ofNat 99955759, Int.negSucc 32499774, Int.ofNat 8799295, Int.negSucc 2015173, Int.ofNat 394238, Int.negSucc 66318,
    Int.ofNat 9638, Int.negSucc 1215, Int.ofNat 134, Int.negSucc 13, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 300969033, Int.ofNat 98012451, Int.ofNat 627351746, Int.ofNat 134210598, Int.negSucc 494352672, Int.negSucc 103126350, Int.ofNat 613884594, Int.ofNat 405030653,
    Int.negSucc 361061738, Int.negSucc 404139855, Int.ofNat 297228172, Int.ofNat 601084823, Int.negSucc 87039423, Int.negSucc 491240471, Int.negSucc 723097375, Int.ofNat 1152735250,
    Int.negSucc 803905203, Int.ofNat 1054720619, Int.negSucc 1403783274, Int.ofNat 78340767, Int.ofNat 1224932973, Int.negSucc 66884847, Int.negSucc 223323244, Int.negSucc 1161511981,
    Int.ofNat 1028922839, Int.negSucc 425985579, Int.ofNat 249723070, Int.ofNat 1288152167, Int.negSucc 2328243370, Int.ofNat 284878675, Int.ofNat 2128220756, Int.negSucc 1552167290,
    Int.negSucc 622959851, Int.ofNat 1413861173, Int.negSucc 533646324, Int.negSucc 439649752, Int.ofNat 620311103, Int.negSucc 293125548, Int.negSucc 18941423, Int.ofNat 129525710,
    Int.negSucc 109017177, Int.ofNat 59019749, Int.negSucc 24265807, Int.ofNat 8042271, Int.negSucc 2212851, Int.ofNat 514164, Int.negSucc 101968, Int.ofNat 17382,
    Int.negSucc 2559, Int.ofNat 326, Int.negSucc 36, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc3_p3 : List (List Int) := [
  [
    Int.negSucc 676830429, Int.ofNat 193284071, Int.ofNat 1350062096, Int.ofNat 364261419, Int.negSucc 1066294806, Int.negSucc 373360252, Int.ofNat 1263412666, Int.ofNat 1027953624,
    Int.negSucc 692628313, Int.negSucc 1053483678, Int.ofNat 469493273, Int.ofNat 1408071846, Int.ofNat 73715996, Int.negSucc 1231986377, Int.negSucc 1399846978, Int.ofNat 1526695739,
    Int.ofNat 49867656, Int.ofNat 532836202, Int.negSucc 1489977653, Int.negSucc 1051743669, Int.ofNat 2860879641, Int.ofNat 223453051, Int.negSucc 519045541, Int.negSucc 1995101075,
    Int.ofNat 213759234, Int.ofNat 1398719859, Int.negSucc 216611949, Int.ofNat 1579208148, Int.negSucc 2712169663, Int.negSucc 1354883195, Int.ofNat 4810546840, Int.negSucc 1814980272,
    Int.negSucc 3070611639, Int.ofNat 3594422909, Int.negSucc 568413400, Int.negSucc 1764871926, Int.ofNat 1771699546, Int.negSucc 658961338, Int.negSucc 185426047, Int.ofNat 417594280,
    Int.negSucc 314826346, Int.ofNat 161488216, Int.negSucc 64013119, Int.ofNat 20616738, Int.negSucc 5535723, Int.ofNat 1257999, Int.negSucc 244261, Int.ofNat 40778,
    Int.negSucc 5880, Int.ofNat 736, Int.negSucc 80, Int.ofNat 8, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 859757376, Int.negSucc 261582149, Int.negSucc 1749127701, Int.negSucc 435690984, Int.ofNat 1376380224, Int.ofNat 404431399, Int.negSucc 1666724923, Int.negSucc 1251918331,
    Int.ofNat 941571402, Int.ofNat 1271554210, Int.negSucc 697016129, Int.negSucc 1764926310, Int.ofNat 44714665, Int.ofNat 1519634666, Int.ofNat 1879751618, Int.negSucc 2442062074,
    Int.ofNat 773821229, Int.negSucc 1451385858, Int.ofNat 2554733262, Int.ofNat 913202905, Int.negSucc 3789166433, Int.ofNat 34952422, Int.ofNat 633460886, Int.ofNat 2792466837,
    Int.negSucc 1133196786, Int.negSucc 935346154, Int.ofNat 182133380, Int.negSucc 2801622335, Int.ofNat 4678159781, Int.ofNat 967017735, Int.negSucc 6504187537, Int.ofNat 3447173938,
    Int.ofNat 3072683538, Int.negSucc 4600730936, Int.ofNat 1286731849, Int.ofNat 1737663666, Int.negSucc 2067435576, Int.ofNat 890586018, Int.ofNat 115377489, Int.negSucc 438699323,
    Int.ofNat 352294359, Int.negSucc 186123638, Int.ofNat 75193758, Int.negSucc 24563967, Int.ofNat 6672601, Int.negSucc 1531792, Int.ofNat 300202, Int.negSucc 50565,
    Int.ofNat 7356, Int.negSucc 928, Int.ofNat 102, Int.negSucc 10, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 332505332, Int.ofNat 116043569, Int.ofNat 709326381, Int.ofNat 144815532, Int.negSucc 552723306, Int.negSucc 92598301, Int.ofNat 702435999, Int.ofNat 435704696,
    Int.negSucc 421638509, Int.negSucc 431772326, Int.ofNat 362426261, Int.ofNat 661586830, Int.negSucc 145766658, Int.negSucc 549535270, Int.negSucc 818701050, Int.ofNat 1403102252,
    Int.negSucc 1053959979, Int.ofNat 1246659528, Int.negSucc 1561037129, Int.negSucc 9953887, Int.ofNat 1665530317, Int.negSucc 354312625, Int.negSucc 199189009, Int.negSucc 1319661340,
    Int.ofNat 1196630051, Int.negSucc 336136862, Int.negSucc 61484033, Int.ofNat 1862180739, Int.negSucc 2954491685, Int.ofNat 278338874, Int.ofNat 2966051365, Int.negSucc 2461261785,
    Int.negSucc 414243643, Int.ofNat 1856297360, Int.negSucc 1071151971, Int.negSucc 179368159, Int.ofNat 628947907, Int.negSucc 403593045, Int.ofNat 76066173, Int.ofNat 78984573,
    Int.negSucc 89531439, Int.ofNat 53406374, Int.negSucc 23111285, Int.ofNat 7915131, Int.negSucc 2229438, Int.ofNat 527369, Int.negSucc 106102, Int.ofNat 18306,
    Int.negSucc 2724, Int.ofNat 351, Int.negSucc 39, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 290847631, Int.ofNat 72939395, Int.ofNat 555474196, Int.ofNat 174992369, Int.negSucc 442069763, Int.negSucc 208447375, Int.ofNat 499743891, Int.ofNat 479232420,
    Int.negSucc 254448372, Int.negSucc 499068180, Int.ofNat 131958311, Int.ofNat 622070873, Int.ofNat 128254313, Int.negSucc 562811893, Int.negSucc 528830909, Int.ofNat 300229450,
    Int.ofNat 616304448, Int.negSucc 325201016, Int.negSucc 168887967, Int.negSucc 747690954, Int.ofNat 1109166814, Int.ofNat 347537034, Int.negSucc 276577077, Int.negSucc 648997810,
    Int.negSucc 529860381, Int.ofNat 1197932163, Int.negSucc 149791381, Int.ofNat 100327854, Int.negSucc 273955016, Int.negSucc 1142437195, Int.ofNat 1816488419, Int.ofNat 18339193,
    Int.negSucc 1922365886, Int.ofNat 1549712277, Int.ofNat 133154736, Int.negSucc 1108729860, Int.ofNat 895304869, Int.negSucc 252466547, Int.negSucc 159349388, Int.ofNat 241568592,
    Int.negSucc 167848893, Int.ofNat 82480911, Int.negSucc 31743965, Int.ofNat 9989993, Int.negSucc 2630204, Int.ofNat 587242, Int.negSucc 112136, Int.ofNat 18416,
    Int.negSucc 2612, Int.ofNat 322, Int.negSucc 35, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 524149801, Int.negSucc 156137891, Int.negSucc 1057401307, Int.negSucc 276298001, Int.ofNat 831483961, Int.ofNat 268801464, Int.negSucc 998435390, Int.negSucc 782732631,
    Int.ofNat 555683830, Int.ofNat 799244392, Int.negSucc 394023419, Int.negSucc 1086039307, Int.negSucc 14339275, Int.ofNat 951320255, Int.ofNat 1107064048, Int.negSucc 1312370707,
    Int.ofNat 154415926, Int.negSucc 557070276, Int.ofNat 1252117066, Int.ofNat 794710262, Int.negSucc 2371172216, Int.negSucc 16506000, Int.ofNat 396458991, Int.ofNat 1584310753,
    Int.negSucc 309678901, Int.negSucc 1022774772, Int.ofNat 299625254, Int.negSucc 1524671235, Int.ofNat 2437683731, Int.ofNat 971559869, Int.negSucc 4071195830, Int.ofNat 1907728717,
    Int.ofNat 2146100914, Int.negSucc 2936095167, Int.ofNat 748237073, Int.ofNat 1154132971, Int.negSucc 1322992234, Int.ofNat 557496864, Int.ofNat 80136543, Int.negSucc 280073692,
    Int.ofNat 222556957, Int.negSucc 116865569, Int.ofNat 46992737, Int.negSucc 15289425, Int.ofNat 4137781, Int.negSucc 946460, Int.ofNat 184815, Int.negSucc 31013,
    Int.ofNat 4494, Int.negSucc 565, Int.ofNat 62, Int.negSucc 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 311205933, Int.ofNat 103253237, Int.ofNat 654622491, Int.ofNat 147375345, Int.negSucc 510081491, Int.negSucc 112075621, Int.ofNat 637547133, Int.ofNat 428931515,
    Int.negSucc 374255336, Int.negSucc 430241243, Int.ofNat 304368484, Int.ofNat 629242025, Int.negSucc 90094895, Int.negSucc 537507513, Int.negSucc 726884714, Int.ofNat 1128008836,
    Int.negSucc 659666812, Int.ofNat 838285373, Int.negSucc 1154711307, Int.negSucc 250094038, Int.ofNat 1618537487, Int.negSucc 312343535, Int.negSucc 154276902, Int.negSucc 1146328205,
    Int.ofNat 745922475, Int.ofNat 135475391, Int.negSucc 243458486, Int.ofNat 1554648281, Int.negSucc 2350439830, Int.negSucc 90901746, Int.ofNat 2817295264, Int.negSucc 2057587293,
    Int.negSucc 656168111, Int.ofNat 1817747957, Int.negSucc 913467471, Int.negSucc 287479904, Int.ofNat 649292007, Int.negSucc 379351329, Int.ofNat 49575218, Int.ofNat 93507092,
    Int.negSucc 94676417, Int.ofNat 54483191, Int.negSucc 23102837, Int.ofNat 7799403, Int.negSucc 2171784, Int.ofNat 508646, Int.negSucc 101400, Int.ofNat 17340,
    Int.negSucc 2557, Int.ofNat 327, Int.negSucc 36, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 59930969, Int.ofNat 7667379, Int.ofNat 91975019, Int.ofNat 49421510, Int.negSucc 76827902, Int.negSucc 80933969, Int.ofNat 66695532, Int.ofNat 128022566,
    Int.negSucc 16340838, Int.negSucc 139004229, Int.negSucc 29641269, Int.ofNat 141527708, Int.ofNat 106562726, Int.negSucc 140866243, Int.negSucc 49923755, Int.negSucc 228551041,
    Int.ofNat 604451722, Int.negSucc 500761012, Int.ofNat 317428184, Int.negSucc 344048784, Int.ofNat 54333988, Int.ofNat 357461502, Int.negSucc 158441911, Int.ofNat 64775942,
    Int.negSucc 596191260, Int.ofNat 656241319, Int.ofNat 17316775, Int.negSucc 525271120, Int.ofNat 711792463, Int.negSucc 676875335, Int.ofNat 91590336, Int.ofNat 744386876,
    Int.negSucc 925257121, Int.ofNat 299835420, Int.ofNat 381001832, Int.negSucc 545391922, Int.ofNat 301933142, Int.negSucc 21902387, Int.negSucc 105416908, Int.ofNat 105762663,
    Int.negSucc 63814147, Int.ofNat 28732746, Int.negSucc 10347711, Int.ofNat 3079377, Int.negSucc 770995, Int.ofNat 164153, Int.negSucc 29912, Int.ofNat 4683,
    Int.negSucc 632, Int.ofNat 74, Int.negSucc 7, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 272032957, Int.negSucc 78748874, Int.negSucc 539124063, Int.negSucc 150384457, Int.ofNat 424461515, Int.ofNat 156774051, Int.negSucc 502429551, Int.negSucc 420742204,
    Int.ofNat 272388256, Int.ofNat 432676865, Int.negSucc 179008767, Int.negSucc 571049127, Int.negSucc 43157631, Int.ofNat 510409844, Int.ofNat 543942612, Int.negSucc 538878989,
    Int.negSucc 165266618, Int.negSucc 49149795, Int.ofNat 442342393, Int.ofNat 547128771, Int.negSucc 1197863525, Int.negSucc 118476600, Int.ofNat 262619663, Int.ofNat 707238134,
    Int.ofNat 117208599, Int.negSucc 805800151, Int.ofNat 203779780, Int.negSucc 566296515, Int.ofNat 893997970, Int.ofNat 780834450, Int.negSucc 2094837563, Int.ofNat 726787467,
    Int.ofNat 1367832598, Int.negSucc 1587577237, Int.ofNat 295758546, Int.ofNat 714222748, Int.negSucc 744187598, Int.ofNat 291665488, Int.ofNat 60855664, Int.negSucc 163010287,
    Int.ofNat 125393929, Int.negSucc 64786881, Int.ofNat 25765351, Int.negSucc 8310667, Int.ofNat 2232598, Int.negSucc 507291, Int.ofNat 98439, Int.negSucc 16418,
    Int.ofNat 2365, Int.negSucc 296, Int.ofNat 32, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc3_p4 : List (List Int) := [
  [
    Int.negSucc 215419555, Int.ofNat 68957206, Int.ofNat 446889041, Int.ofNat 108444674, Int.negSucc 348269008, Int.negSucc 91935493, Int.ofNat 429434558, Int.ofNat 308994369,
    Int.negSucc 246904837, Int.negSucc 312731048, Int.ofNat 190461377, Int.ofNat 441525860, Int.negSucc 34917965, Int.negSucc 385888379, Int.negSucc 479390525, Int.ofNat 670205117,
    Int.negSucc 262368332, Int.ofNat 385928402, Int.negSucc 622574747, Int.negSucc 304013745, Int.ofNat 1134878401, Int.negSucc 176589838, Int.negSucc 114183952, Int.negSucc 724163347,
    Int.ofNat 292944175, Int.ofNat 345628846, Int.negSucc 254801160, Int.ofNat 941227672, Int.negSucc 1362855555, Int.negSucc 279504777, Int.ofNat 1967988049, Int.negSucc 1261112816,
    Int.negSucc 629426669, Int.ofNat 1312447204, Int.negSucc 577490441, Int.negSucc 274867381, Int.ofNat 489170598, Int.negSucc 265191969, Int.ofNat 21786673, Int.ofNat 76517380,
    Int.negSucc 72188002, Int.ofNat 40494926, Int.negSucc 16912666, Int.ofNat 5647037, Int.negSucc 1558430, Int.ofNat 362143, Int.negSucc 71671, Int.ofNat 12170,
    Int.negSucc 1782, Int.ofNat 226, Int.negSucc 25, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11485514, Int.negSucc 9068154, Int.negSucc 42896093, Int.ofNat 3581839, Int.ofNat 30309296, Int.negSucc 24180817, Int.negSucc 52049797, Int.ofNat 5543109,
    Int.ofNat 42004441, Int.negSucc 10520394, Int.negSucc 54686512, Int.negSucc 13558194, Int.ofNat 65553874, Int.ofNat 3145367, Int.ofNat 71179135, Int.negSucc 262088547,
    Int.ofNat 379893184, Int.negSucc 344184392, Int.ofNat 284140766, Int.negSucc 96398035, Int.negSucc 247612648, Int.ofNat 283142058, Int.negSucc 105675487, Int.ofNat 207544289,
    Int.negSucc 378069029, Int.ofNat 245473551, Int.ofNat 115720688, Int.negSucc 524416431, Int.ofNat 695776542, Int.negSucc 311974839, Int.negSucc 386765398, Int.ofNat 709584599,
    Int.negSucc 401157710, Int.negSucc 108700340, Int.ofNat 343599426, Int.negSucc 255741950, Int.ofNat 70179222, Int.ofNat 42834009, Int.negSucc 64301214, Int.ofNat 43934000,
    Int.negSucc 21065169, Int.ofNat 7819014, Int.negSucc 2333539, Int.ofNat 568324, Int.negSucc 112904, Int.ofNat 17947, Int.negSucc 2146, Int.ofNat 151,
    Int.ofNat 5, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 133594437, Int.negSucc 38195816, Int.negSucc 259010725, Int.negSucc 76271160, Int.ofNat 204488722, Int.ofNat 84405593, Int.negSucc 238871685, Int.negSucc 212788872,
    Int.ofNat 125860510, Int.ofNat 220058065, Int.negSucc 76099107, Int.negSucc 283736468, Int.negSucc 38542560, Int.ofNat 257665878, Int.ofNat 252619860, Int.negSucc 197178572,
    Int.negSucc 194150336, Int.ofNat 81926209, Int.ofNat 133558955, Int.ofNat 308058342, Int.negSucc 535630279, Int.negSucc 151823270, Int.ofNat 188219141, Int.ofNat 275611157,
    Int.ofNat 181646578, Int.negSucc 490069799, Int.ofNat 77510172, Int.negSucc 134579390, Int.ofNat 241201678, Int.ofNat 511307696, Int.negSucc 987944370, Int.ofNat 191941577,
    Int.ofNat 812089277, Int.negSucc 803348700, Int.ofNat 83459935, Int.ofNat 418883449, Int.negSucc 397211567, Int.ofNat 143063472, Int.ofNat 41736612, Int.negSucc 90465334,
    Int.ofNat 67334561, Int.negSucc 34214472, Int.ofNat 13454480, Int.negSucc 4302277, Int.ofNat 1147472, Int.negSucc 259091, Int.ofNat 49989, Int.negSucc 8293,
    Int.ofNat 1189, Int.negSucc 148, Int.ofNat 16, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 122487895, Int.ofNat 38771413, Int.ofNat 250924168, Int.ofNat 64131585, Int.negSucc 195470231, Int.negSucc 57941921, Int.ofNat 239090660, Int.ofNat 180751246,
    Int.negSucc 135141331, Int.negSucc 184035231, Int.ofNat 99939477, Int.ofNat 253825550, Int.negSucc 8129177, Int.negSucc 226225467, Int.negSucc 261456345, Int.ofNat 331242130,
    Int.negSucc 60804586, Int.ofNat 129628727, Int.negSucc 274450092, Int.negSucc 227557880, Int.ofNat 642733847, Int.negSucc 65171516, Int.negSucc 89447203, Int.negSucc 365747976,
    Int.ofNat 60678980, Int.ofNat 307007696, Int.negSucc 174473731, Int.ofNat 462918078, Int.negSucc 644096697, Int.negSucc 269647355, Int.ofNat 1137865766, Int.negSucc 644411218,
    Int.negSucc 447488750, Int.ofNat 785133215, Int.negSucc 313141719, Int.negSucc 188537158, Int.ofNat 298719939, Int.negSucc 155479104, Int.ofNat 9197982, Int.ofNat 47594674,
    Int.negSucc 43572032, Int.ofNat 24136103, Int.negSucc 9998100, Int.ofNat 3317252, Int.negSucc 910582, Int.ofNat 210579, Int.negSucc 41486, Int.ofNat 7014,
    Int.negSucc 1023, Int.ofNat 129, Int.negSucc 14, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16224578, Int.negSucc 7661434, Int.negSucc 43941217, Int.negSucc 4634117, Int.ofNat 32176889, Int.negSucc 6507371, Int.negSucc 46951986, Int.negSucc 13584486,
    Int.ofNat 32881695, Int.ofNat 11587382, Int.negSucc 35727032, Int.negSucc 29024300, Int.ofNat 33906218, Int.ofNat 23059276, Int.ofNat 56904032, Int.negSucc 156448254,
    Int.ofNat 184654834, Int.negSucc 165592198, Int.ofNat 141469285, Int.ofNat 2941056, Int.negSucc 219298041, Int.ofNat 183954583, Int.negSucc 66956757, Int.ofNat 141488372,
    Int.negSucc 172971118, Int.ofNat 45054051, Int.ofNat 126060685, Int.negSucc 335643483, Int.ofNat 413252424, Int.negSucc 109938609, Int.negSucc 344334155, Int.ofNat 459356664,
    Int.negSucc 173491753, Int.negSucc 145698612, Int.ofNat 229974506, Int.negSucc 129399925, Int.ofNat 11729051, Int.ofNat 39902321, Int.negSucc 38578474, Int.ofNat 21466474,
    Int.negSucc 8491611, Int.ofNat 2486063, Int.negSucc 515153, Int.ofNat 55613, Int.ofNat 8461, Int.negSucc 6362, Int.ofNat 1986, Int.negSucc 444,
    Int.ofNat 78, Int.negSucc 11, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 67658152, Int.negSucc 19504336, Int.negSucc 128595591, Int.negSucc 38882252, Int.ofNat 101927271, Int.ofNat 44742298, Int.negSucc 118136030, Int.negSucc 109348669,
    Int.ofNat 60946259, Int.ofNat 113378984, Int.negSucc 34801596, Int.negSucc 144621292, Int.negSucc 25484793, Int.ofNat 132123944, Int.ofNat 123281712, Int.negSucc 77953484,
    Int.negSucc 132732271, Int.ofNat 70702602, Int.ofNat 49945353, Int.ofNat 153492905, Int.negSucc 231296708, Int.negSucc 132121289, Int.ofNat 133037890, Int.ofNat 106852784,
    Int.ofNat 126745681, Int.negSucc 255944175, Int.ofNat 3685368, Int.ofNat 886984, Int.ofNat 45165433, Int.ofNat 296891732, Int.negSucc 465177909, Int.ofNat 17754248,
    Int.ofNat 468489052, Int.negSucc 408777360, Int.ofNat 9680850, Int.ofNat 243144120, Int.negSucc 214043412, Int.ofNat 71197423, Int.ofNat 26995925, Int.negSucc 50640516,
    Int.ofNat 36705371, Int.negSucc 18402984, Int.ofNat 7173224, Int.negSucc 2278764, Int.ofNat 604625, Int.negSucc 135937, Int.ofNat 26134, Int.negSucc 4323,
    Int.ofNat 618, Int.negSucc 77, Int.ofNat 8, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 64665812, Int.ofNat 20786738, Int.ofNat 131188347, Int.ofNat 34419375, Int.negSucc 102086214, Int.negSucc 31962628, Int.ofNat 124712979, Int.ofNat 96878622,
    Int.negSucc 69750520, Int.negSucc 98927651, Int.ofNat 50468749, Int.ofNat 135004993, Int.negSucc 808735, Int.negSucc 122157570, Int.negSucc 133998684, Int.ofNat 158114171,
    Int.negSucc 1672325, Int.ofNat 36410039, Int.negSucc 117712264, Int.negSucc 136348382, Int.ofNat 333333634, Int.negSucc 11793195, Int.negSucc 69186018, Int.negSucc 167880368,
    Int.negSucc 7482489, Int.ofNat 198332658, Int.negSucc 97083226, Int.ofNat 213291102, Int.negSucc 288522390, Int.negSucc 188861282, Int.ofNat 615671904, Int.negSucc 317683199,
    Int.negSucc 273149675, Int.ofNat 437869046, Int.negSucc 167394677, Int.negSucc 108588322, Int.ofNat 166346893, Int.negSucc 86155222, Int.ofNat 5583897, Int.ofNat 25580013,
    Int.negSucc 23489215, Int.ofNat 13002196, Int.negSucc 5378600, Int.ofNat 1781822, Int.negSucc 488345, Int.ofNat 112759, Int.negSucc 22181, Int.ofNat 3744,
    Int.negSucc 545, Int.ofNat 69, Int.negSucc 7, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4568076, Int.negSucc 2953597, Int.negSucc 15191164, Int.negSucc 906239, Int.ofNat 10399928, Int.negSucc 4876349, Int.negSucc 16979074, Int.negSucc 2020902,
    Int.ofNat 12822883, Int.ofNat 1022525, Int.negSucc 15184339, Int.negSucc 7610646, Int.ofNat 17254038, Int.ofNat 6858740, Int.ofNat 19803920, Int.negSucc 66078491,
    Int.ofNat 81870115, Int.negSucc 64607386, Int.ofNat 45202070, Int.ofNat 15211407, Int.negSucc 114312588, Int.ofNat 105892755, Int.negSucc 39384402, Int.ofNat 56060203,
    Int.negSucc 65926683, Int.negSucc 3983108, Int.ofNat 90397884, Int.negSucc 171013877, Int.ofNat 187327261, Int.negSucc 38379256, Int.negSucc 182816048, Int.ofNat 245289936,
    Int.negSucc 100762428, Int.negSucc 75350268, Int.ofNat 132901233, Int.negSucc 83231790, Int.ofNat 14365915, Int.ofNat 21052172, Int.negSucc 24280542, Int.ofNat 15238075,
    Int.negSucc 6918939, Int.ofNat 2456909, Int.negSucc 703781, Int.ofNat 164383, Int.negSucc 31160, Int.ofNat 4664, Int.negSucc 505, Int.ofNat 25,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc3_p5 : List (List Int) := [
  [
    Int.ofNat 37855178, Int.negSucc 11252923, Int.negSucc 71791294, Int.negSucc 21107921, Int.ofNat 57026113, Int.ofNat 24071411, Int.negSucc 66493147, Int.negSucc 60338052,
    Int.ofNat 34541686, Int.ofNat 62388208, Int.negSucc 20514401, Int.negSucc 80548935, Int.negSucc 13145035, Int.ofNat 72896976, Int.ofNat 70115437, Int.negSucc 48831299,
    Int.negSucc 63727040, Int.ofNat 27251606, Int.ofNat 42133245, Int.ofNat 70091575, Int.negSucc 114248290, Int.negSucc 88054947, Int.ofNat 86313058, Int.ofNat 56654145,
    Int.ofNat 57160614, Int.negSucc 117078425, Int.negSucc 19805226, Int.ofNat 8433728, Int.ofNat 29397930, Int.ofNat 154200607, Int.negSucc 246317392, Int.ofNat 1676527,
    Int.ofNat 261456381, Int.negSucc 223152160, Int.ofNat 631315, Int.ofNat 137872557, Int.negSucc 119575804, Int.ofNat 39106773, Int.ofNat 15660844, Int.negSucc 28622403,
    Int.ofNat 20659472, Int.negSucc 10343164, Int.ofNat 4029983, Int.negSucc 1280457, Int.ofNat 339951, Int.negSucc 76507, Int.ofNat 14729, Int.negSucc 2441,
    Int.ofNat 350, Int.negSucc 43, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29558689, Int.ofNat 9964354, Int.ofNat 59517916, Int.ofNat 15659054, Int.negSucc 46205428, Int.negSucc 14488288, Int.ofNat 56842459, Int.ofNat 44429947,
    Int.negSucc 31671048, Int.negSucc 45381055, Int.ofNat 22980189, Int.ofNat 62012348, Int.ofNat 23632, Int.negSucc 56889540, Int.negSucc 60051071, Int.ofNat 68360366,
    Int.ofNat 7082740, Int.ofNat 7287481, Int.negSucc 46564809, Int.negSucc 65048592, Int.ofNat 147752553, Int.ofNat 7914774, Int.negSucc 47705931, Int.negSucc 62874125,
    Int.negSucc 16360792, Int.ofNat 99593451, Int.negSucc 42746319, Int.ofNat 85537293, Int.negSucc 113991044, Int.negSucc 105471753, Int.ofNat 293630653, Int.negSucc 143045387,
    Int.negSucc 138742918, Int.ofNat 214907619, Int.negSucc 83968170, Int.negSucc 49696701, Int.ofNat 79415796, Int.negSucc 42575350, Int.ofNat 4404438, Int.ofNat 10914899,
    Int.negSucc 10492675, Int.ofNat 5888478, Int.negSucc 2452008, Int.ofNat 815476, Int.negSucc 224089, Int.ofNat 51846, Int.negSucc 10216, Int.ofNat 1727,
    Int.negSucc 252, Int.ofNat 32, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2333756, Int.negSucc 224645, Int.ofNat 1859248, Int.ofNat 1648705, Int.negSucc 2399971, Int.negSucc 4377007, Int.ofNat 568117, Int.ofNat 5318899,
    Int.ofNat 1189442, Int.negSucc 5840085, Int.negSucc 3549776, Int.ofNat 5350970, Int.ofNat 7995224, Int.negSucc 3616181, Int.negSucc 1257077, Int.negSucc 16208800,
    Int.ofNat 28629777, Int.negSucc 14090961, Int.negSucc 1748213, Int.ofNat 12318477, Int.negSucc 43567073, Int.ofNat 53970664, Int.negSucc 20054549, Int.ofNat 7038533,
    Int.negSucc 13630568, Int.negSucc 15169714, Int.ofNat 55972280, Int.negSucc 70633000, Int.ofNat 59335456, Int.negSucc 7867107, Int.negSucc 74175905, Int.ofNat 112080565,
    Int.negSucc 60774776, Int.negSucc 25878036, Int.ofNat 69343720, Int.negSucc 53941802, Int.ofNat 16717982, Int.ofNat 8427869, Int.negSucc 14738767, Int.ofNat 10997453,
    Int.negSucc 5763830, Int.ofNat 2363965, Int.negSucc 793308, Int.ofNat 222994, Int.negSucc 53238, Int.ofNat 10889, Int.negSucc 1918, Int.ofNat 292,
    Int.negSucc 38, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20266150, Int.negSucc 6144277, Int.negSucc 38284052, Int.negSucc 11005823, Int.ofNat 30502185, Int.ofNat 12528353, Int.negSucc 35672199, Int.negSucc 31950956,
    Int.ofNat 18597092, Int.ofNat 32963845, Int.negSucc 11320532, Int.negSucc 42953157, Int.negSucc 6737056, Int.ofNat 38482176, Int.ofNat 38006098, Int.negSucc 28080034,
    Int.negSucc 29732652, Int.ofNat 8916326, Int.ofNat 29458609, Int.ofNat 29388265, Int.negSucc 52372986, Int.negSucc 55159034, Int.ofNat 51958266, Int.ofNat 28829312,
    Int.ofNat 24074769, Int.negSucc 49280204, Int.negSucc 22795579, Int.ofNat 10336814, Int.ofNat 16103376, Int.ofNat 76359172, Int.negSucc 121949534, Int.negSucc 6718902,
    Int.ofNat 140804243, Int.negSucc 115136613, Int.negSucc 4435170, Int.ofNat 76196646, Int.negSucc 64157760, Int.ofNat 20149759, Int.ofNat 9153592, Int.negSucc 15787556,
    Int.ofNat 11274268, Int.negSucc 5618376, Int.ofNat 2183677, Int.negSucc 692888, Int.ofNat 183840, Int.negSucc 41371, Int.ofNat 7968, Int.negSucc 1321,
    Int.ofNat 189, Int.negSucc 23, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13464352, Int.ofNat 4805494, Int.ofNat 26893489, Int.ofNat 7100264, Int.negSucc 20802014, Int.negSucc 6514061, Int.ofNat 25836444, Int.ofNat 20319003,
    Int.negSucc 14339600, Int.negSucc 20759758, Int.ofNat 10456730, Int.ofNat 28421137, Int.ofNat 165350, Int.negSucc 26542398, Int.negSucc 26689598, Int.ofNat 29057425,
    Int.ofNat 7578632, Int.negSucc 2081687, Int.negSucc 16819356, Int.negSucc 31720785, Int.ofNat 65658359, Int.ofNat 10220931, Int.negSucc 30398164, Int.negSucc 20988895,
    Int.negSucc 14944378, Int.ofNat 51267370, Int.negSucc 19711696, Int.ofNat 33255035, Int.negSucc 42484451, Int.negSucc 59159634, Int.ofNat 142104271, Int.negSucc 65540097,
    Int.negSucc 70507500, Int.ofNat 106876039, Int.negSucc 43457322, Int.negSucc 22052543, Int.ofNat 37972971, Int.negSucc 21356465, Int.ofNat 3243013, Int.ofNat 4407305,
    Int.negSucc 4581248, Int.ofNat 2628183, Int.negSucc 1105900, Int.ofNat 370073, Int.negSucc 102118, Int.ofNat 23700, Int.negSucc 4682, Int.ofNat 793,
    Int.negSucc 116, Int.ofNat 14, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3749682, Int.ofNat 499957, Int.ofNat 5970762, Int.ofNat 2202202, Int.negSucc 5275401, Int.negSucc 3766111, Int.ofNat 4916167, Int.ofNat 6602081,
    Int.negSucc 1887004, Int.negSucc 6969358, Int.negSucc 226781, Int.ofNat 7990707, Int.ofNat 4628142, Int.negSucc 6169402, Int.negSucc 6066807, Int.negSucc 2500949,
    Int.ofNat 13962341, Int.negSucc 3174948, Int.negSucc 8969517, Int.ofNat 5076187, Int.negSucc 14785055, Int.ofNat 29899794, Int.negSucc 10971427, Int.negSucc 5699351,
    Int.negSucc 3213202, Int.negSucc 7560797, Int.ofNat 32457271, Int.negSucc 32650839, Int.ofNat 19983469, Int.negSucc 4464969, Int.negSucc 28459862, Int.ofNat 57323191,
    Int.negSucc 42621375, Int.negSucc 5240060, Int.ofNat 39202691, Int.negSucc 37065353, Int.ofNat 15135971, Int.ofNat 3124941, Int.negSucc 9445993, Int.ofNat 7916447,
    Int.negSucc 4457601, Int.ofNat 1934762, Int.negSucc 682150, Int.ofNat 200643, Int.negSucc 50003, Int.ofNat 10661, Int.negSucc 1957, Int.ofNat 310,
    Int.negSucc 42, Int.ofNat 5, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11914217, Int.negSucc 3619035, Int.negSucc 22641105, Int.negSucc 6421012, Int.ofNat 18023687, Int.ofNat 7204454, Int.negSucc 21148458, Int.negSucc 18649871,
    Int.ofNat 11110739, Int.ofNat 19214943, Int.negSucc 6916583, Int.negSucc 25178940, Int.negSucc 3572254, Int.ofNat 22470371, Int.ofNat 22667636, Int.negSucc 18013846,
    Int.negSucc 14972372, Int.ofNat 2908170, Int.ofNat 19116003, Int.ofNat 16520162, Int.negSucc 32152208, Int.negSucc 30117709, Int.ofNat 29042767, Int.ofNat 18649461,
    Int.ofNat 11413448, Int.negSucc 27040444, Int.negSucc 12669720, Int.ofNat 2683527, Int.ofNat 14001802, Int.ofNat 42036046, Int.negSucc 72743299, Int.negSucc 77759,
    Int.ofNat 79536094, Int.negSucc 67171161, Int.negSucc 1155249, Int.ofNat 43212616, Int.negSucc 36984428, Int.ofNat 11851233, Int.ofNat 5106972, Int.negSucc 9040763,
    Int.ofNat 6495097, Int.negSucc 3247550, Int.ofNat 1265208, Int.negSucc 402212, Int.ofNat 106887, Int.negSucc 24088, Int.ofNat 4645, Int.negSucc 771,
    Int.ofNat 110, Int.negSucc 13, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5706958, Int.ofNat 2217419, Int.ofNat 11545825, Int.ofNat 2890421, Int.negSucc 8855512, Int.negSucc 2375636, Int.ofNat 11285944, Int.ofNat 8388356,
    Int.negSucc 6394052, Int.negSucc 8517515, Int.ofNat 4967815, Int.ofNat 12006244, Int.negSucc 641870, Int.negSucc 11334301, Int.negSucc 11566429, Int.ofNat 14130966,
    Int.ofNat 767803, Int.ofNat 517768, Int.negSucc 8022996, Int.negSucc 13301653, Int.ofNat 29785474, Int.ofNat 3536118, Int.negSucc 15107155, Int.negSucc 7663866,
    Int.negSucc 5413324, Int.ofNat 21608737, Int.negSucc 10227874, Int.ofNat 17700716, Int.negSucc 21558207, Int.negSucc 26192134, Int.ofNat 67849710, Int.negSucc 36253189,
    Int.negSucc 27684475, Int.ofNat 49945197, Int.negSucc 24818967, Int.negSucc 5625075, Int.ofNat 15689336, Int.negSucc 10312426, Int.ofNat 2740645, Int.ofNat 1001007,
    Int.negSucc 1534987, Int.ofNat 962478, Int.negSucc 422520, Int.ofNat 145121, Int.negSucc 40788, Int.ofNat 9602, Int.negSucc 1919, Int.ofNat 328,
    Int.negSucc 48, Int.ofNat 6, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc3_p6 : List (List Int) := [
  [
    Int.negSucc 4060388, Int.ofNat 827564, Int.ofNat 7320944, Int.ofNat 2343455, Int.negSucc 6064577, Int.negSucc 3223449, Int.ofNat 6446735, Int.ofNat 6723859,
    Int.negSucc 3087978, Int.negSucc 7015191, Int.ofNat 1231111, Int.ofNat 8582185, Int.ofNat 2766292, Int.negSucc 7144574, Int.negSucc 7401246, Int.ofNat 2900002,
    Int.ofNat 8500255, Int.negSucc 1200794, Int.negSucc 7960283, Int.negSucc 2081297, Int.ofNat 2498112, Int.ofNat 15073552, Int.negSucc 6253871, Int.negSucc 9440934,
    Int.negSucc 2346468, Int.ofNat 2833695, Int.ofNat 14314592, Int.negSucc 11541673, Int.ofNat 2537161, Int.negSucc 7677319, Int.ofNat 1228623, Int.ofNat 23743121,
    Int.negSucc 31956436, Int.ofNat 8883354, Int.ofNat 18389329, Int.negSucc 24756221, Int.ofNat 13445356, Int.negSucc 463786, Int.negSucc 5482881, Int.ofNat 5422041,
    Int.negSucc 3303022, Int.ofNat 1510998, Int.negSucc 554589, Int.ofNat 168588, Int.negSucc 43215, Int.ofNat 9445, Int.negSucc 1772, Int.ofNat 287,
    Int.negSucc 40, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6335223, Int.negSucc 1916007, Int.negSucc 12223174, Int.negSucc 3387008, Int.ofNat 9702615, Int.ofNat 3674646, Int.negSucc 11454979, Int.negSucc 9790809,
    Int.ofNat 6115255, Int.ofNat 10063303, Int.negSucc 3960762, Int.negSucc 13315928, Int.negSucc 1454922, Int.ofNat 11812786, Int.ofNat 12407522, Int.negSucc 11236934,
    Int.negSucc 5316605, Int.negSucc 757701, Int.ofNat 11663153, Int.ofNat 8727599, Int.negSucc 19757953, Int.negSucc 12212453, Int.ofNat 12851831, Int.ofNat 12268020,
    Int.ofNat 3333658, Int.negSucc 13413830, Int.negSucc 4498346, Int.negSucc 3448020, Int.ofNat 13085210, Int.ofNat 19391001, Int.negSucc 40950209, Int.ofNat 5536665,
    Int.ofNat 38133430, Int.negSucc 35442899, Int.ofNat 1621348, Int.ofNat 20784208, Int.negSucc 18728401, Int.ofNat 6368939, Int.ofNat 2311230, Int.negSucc 4469011,
    Int.ofNat 3269938, Int.negSucc 1650739, Int.ofNat 647298, Int.negSucc 206793, Int.ofNat 55174, Int.negSucc 12475, Int.ofNat 2412, Int.negSucc 401,
    Int.ofNat 57, Int.negSucc 7, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1707964, Int.ofNat 766050, Int.ofNat 3551624, Int.ofNat 786466, Int.negSucc 2683760, Int.negSucc 469364, Int.ofNat 3587808, Int.ofNat 2361184,
    Int.negSucc 2114179, Int.negSucc 2362116, Int.ofNat 1824470, Int.ofNat 3557145, Int.negSucc 643550, Int.negSucc 3404587, Int.negSucc 3656845, Int.ofNat 5478701,
    Int.negSucc 1560058, Int.ofNat 1376526, Int.negSucc 3296150, Int.negSucc 3617864, Int.ofNat 9987277, Int.ofNat 468397, Int.negSucc 5649105, Int.negSucc 1828334,
    Int.negSucc 584457, Int.ofNat 5834724, Int.negSucc 3925078, Int.ofNat 7626836, Int.negSucc 9048328, Int.negSucc 7909445, Int.ofNat 24409316, Int.negSucc 15872895,
    Int.negSucc 6637979, Int.ofNat 17322404, Int.negSucc 11033169, Int.ofNat 527007, Int.ofNat 4372185, Int.negSucc 3759805, Int.ofNat 1590221, Int.negSucc 199124,
    Int.negSucc 222472, Int.ofNat 199006, Int.negSucc 99081, Int.ofNat 36438, Int.negSucc 10712, Int.ofNat 2606, Int.negSucc 535, Int.ofNat 93,
    Int.negSucc 14, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2559126, Int.ofNat 572703, Int.ofNat 4805846, Int.ofNat 1465903, Int.negSucc 3908566, Int.negSucc 1847236, Int.ofNat 4308018, Int.ofNat 4138405,
    Int.negSucc 2175976, Int.negSucc 4297760, Int.ofNat 1098060, Int.ofNat 5383999, Int.ofNat 1250216, Int.negSucc 4567843, Int.negSucc 4879064, Int.ofNat 3150404,
    Int.ofNat 3685507, Int.ofNat 36229, Int.negSucc 4922937, Int.negSucc 2745343, Int.ofNat 5515892, Int.ofNat 5586301, Int.negSucc 2417460, Int.negSucc 6975656,
    Int.negSucc 819198, Int.ofNat 3723519, Int.ofNat 4707863, Int.negSucc 1973769, Int.negSucc 2932651, Int.negSucc 4875969, Int.ofNat 7165494, Int.ofNat 6838230,
    Int.negSucc 16773862, Int.ofNat 8272756, Int.ofNat 6710568, Int.negSucc 12353106, Int.ofNat 7762721, Int.negSucc 1021879, Int.negSucc 2500433, Int.ofNat 2771195,
    Int.negSucc 1765756, Int.ofNat 830217, Int.negSucc 310791, Int.ofNat 95946, Int.negSucc 24908, Int.ofNat 5503, Int.negSucc 1042, Int.ofNat 170,
    Int.negSucc 24, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2722531, Int.negSucc 795248, Int.negSucc 5302792, Int.negSucc 1457411, Int.ofNat 4211336, Int.ofNat 1567482, Int.negSucc 4958729, Int.negSucc 4184266,
    Int.ofNat 2666368, Int.ofNat 4297265, Int.negSucc 1742250, Int.negSucc 5696420, Int.negSucc 546750, Int.ofNat 5000647, Int.ofNat 5444764, Int.negSucc 5259530,
    Int.negSucc 1510618, Int.negSucc 1138101, Int.ofNat 5595174, Int.ofNat 3616987, Int.negSucc 9130306, Int.negSucc 3965380, Int.ofNat 4244122, Int.ofNat 6376844,
    Int.ofNat 361772, Int.negSucc 5176717, Int.negSucc 1506910, Int.negSucc 2816402, Int.ofNat 7374379, Int.ofNat 6875241, Int.negSucc 17223697, Int.ofNat 3247454,
    Int.ofNat 15052471, Int.negSucc 14363217, Int.ofNat 572334, Int.ofNat 8638342, Int.negSucc 7733323, Int.ofNat 2564795, Int.ofNat 1045109, Int.negSucc 1920191,
    Int.ofNat 1394943, Int.negSucc 702494, Int.ofNat 275188, Int.negSucc 87875, Int.ofNat 23441, Int.negSucc 5299, Int.ofNat 1024, Int.negSucc 170,
    Int.ofNat 24, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 593071, Int.ofNat 257647, Int.ofNat 1230336, Int.ofNat 267249, Int.negSucc 936859, Int.negSucc 163678, Int.ofNat 1240854, Int.ofNat 811760,
    Int.negSucc 731571, Int.negSucc 810561, Int.ofNat 630786, Int.ofNat 1225612, Int.negSucc 218725, Int.negSucc 1143725, Int.negSucc 1297593, Int.ofNat 1977753,
    Int.negSucc 747098, Int.ofNat 785001, Int.negSucc 1478455, Int.negSucc 925155, Int.ofNat 3163246, Int.ofNat 269348, Int.negSucc 1851615, Int.negSucc 833413,
    Int.ofNat 205048, Int.ofNat 1408200, Int.negSucc 891847, Int.ofNat 2514379, Int.negSucc 3324676, Int.negSucc 2192205, Int.ofNat 7697154, Int.negSucc 5012984,
    Int.negSucc 2186385, Int.ofNat 5488597, Int.negSucc 3348757, Int.negSucc 15273, Int.ofNat 1483212, Int.negSucc 1189293, Int.ofNat 454149, Int.negSucc 13959,
    Int.negSucc 101132, Int.ofNat 77484, Int.negSucc 36856, Int.ofNat 13260, Int.negSucc 3848, Int.ofNat 928, Int.negSucc 189, Int.ofNat 33,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 922971, Int.ofNat 201406, Int.ofNat 1753674, Int.ofNat 533441, Int.negSucc 1421850, Int.negSucc 661886, Int.ofNat 1570058, Int.ofNat 1489585,
    Int.negSucc 800406, Int.negSucc 1546617, Int.ofNat 412152, Int.ofNat 1938520, Int.ofNat 419346, Int.negSucc 1644755, Int.negSucc 1782819, Int.ofNat 1244184,
    Int.ofNat 1180771, Int.ofNat 109178, Int.negSucc 1768657, Int.negSucc 1161799, Int.ofNat 2429158, Int.ofNat 1465801, Int.negSucc 465449, Int.negSucc 2796819,
    Int.negSucc 169844, Int.ofNat 1536806, Int.ofNat 1226343, Int.negSucc 128927, Int.negSucc 1584336, Int.negSucc 1583739, Int.ofNat 2955545, Int.ofNat 1819709,
    Int.negSucc 5633552, Int.ofNat 3005775, Int.ofNat 2152253, Int.negSucc 4217885, Int.ofNat 2706025, Int.negSucc 380421, Int.negSucc 857342, Int.ofNat 963532,
    Int.negSucc 617542, Int.ofNat 291438, Int.negSucc 109395, Int.ofNat 33842, Int.negSucc 8799, Int.ofNat 1946, Int.negSucc 369, Int.ofNat 60,
    Int.negSucc 8, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 987680, Int.negSucc 268129, Int.negSucc 1925797, Int.negSucc 538098, Int.ofNat 1535552, Int.ofNat 594060, Int.negSucc 1783567, Int.negSucc 1528675,
    Int.ofNat 953892, Int.ofNat 1572899, Int.negSucc 602907, Int.negSucc 2063028, Int.negSucc 230609, Int.ofNat 1789250, Int.ofNat 1984888, Int.negSucc 1883184,
    Int.negSucc 533774, Int.negSucc 511903, Int.ofNat 2106709, Int.ofNat 1295204, Int.negSucc 3338416, Int.negSucc 1165804, Int.ofNat 1049749, Int.ofNat 2683781,
    Int.negSucc 67370, Int.negSucc 1748696, Int.negSucc 565769, Int.negSucc 1101163, Int.ofNat 2859144, Int.ofNat 2048928, Int.negSucc 5606418, Int.ofNat 786229,
    Int.ofNat 5282729, Int.negSucc 4656037, Int.negSucc 286375, Int.ofNat 3328900, Int.negSucc 2755249, Int.ofNat 795679, Int.ofNat 491198, Int.negSucc 759333,
    Int.ofNat 532926, Int.negSucc 264080, Int.ofNat 102425, Int.negSucc 32477, Int.ofNat 8616, Int.negSucc 1939, Int.ofNat 373, Int.negSucc 61,
    Int.ofNat 8, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc3_p7 : List (List Int) := [
  [
    Int.negSucc 373684, Int.ofNat 119031, Int.ofNat 745337, Int.ofNat 191881, Int.negSucc 586118, Int.negSucc 185410, Int.ofNat 710112, Int.ofNat 555275,
    Int.negSucc 394283, Int.negSucc 566105, Int.ofNat 283723, Int.ofNat 775957, Int.ofNat 12389, Int.negSucc 684394, Int.negSucc 779416, Int.ofNat 907769,
    Int.negSucc 63548, Int.ofNat 350779, Int.negSucc 893784, Int.negSucc 484914, Int.ofNat 1496180, Int.ofNat 310634, Int.negSucc 580842, Int.negSucc 921736,
    Int.ofNat 139091, Int.ofNat 654818, Int.negSucc 10210, Int.ofNat 833657, Int.negSucc 1494576, Int.negSucc 859816, Int.ofNat 2910066, Int.negSucc 1204931,
    Int.negSucc 1734204, Int.ofNat 2222119, Int.negSucc 553793, Int.negSucc 864866, Int.ofNat 991779, Int.negSucc 427113, Int.negSucc 45602, Int.ofNat 197397,
    Int.negSucc 159180, Int.ofNat 84017, Int.negSucc 33875, Int.ofNat 11041, Int.negSucc 2992, Int.ofNat 685, Int.negSucc 134, Int.ofNat 22,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 104079, Int.ofNat 14546, Int.ofNat 191685, Int.ofNat 65808, Int.negSucc 158810, Int.negSucc 92012, Int.ofNat 162368, Int.ofNat 178237,
    Int.negSucc 76366, Int.negSucc 187306, Int.ofNat 22630, Int.ofNat 220537, Int.ofNat 78691, Int.negSucc 182375, Int.negSucc 189548, Int.ofNat 59174,
    Int.ofNat 244494, Int.negSucc 55083, Int.negSucc 151757, Int.negSucc 148907, Int.ofNat 203025, Int.ofNat 184730, Int.ofNat 56936, Int.negSucc 374684,
    Int.negSucc 66093, Int.ofNat 196704, Int.ofNat 201149, Int.negSucc 160106, Int.negSucc 27530, Int.negSucc 134697, Int.ofNat 13205, Int.ofNat 562653,
    Int.negSucc 726669, Int.ofNat 139443, Int.ofNat 516289, Int.negSucc 634307, Int.ofNat 321822, Int.ofNat 11627, Int.negSucc 155521, Int.ofNat 145943,
    Int.negSucc 87110, Int.ofNat 39360, Int.negSucc 14313, Int.ofNat 4316, Int.negSucc 1098, Int.ofNat 238, Int.negSucc 44, Int.ofNat 7,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 229661, Int.negSucc 56906, Int.negSucc 445299, Int.negSucc 128530, Int.ofNat 357053, Int.ofNat 148184, Int.negSucc 406818, Int.negSucc 361053,
    Int.ofNat 214411, Int.ofNat 372815, Int.negSucc 126932, Int.negSucc 480309, Int.negSucc 70520, Int.ofNat 412636, Int.ofNat 457127, Int.negSucc 399027,
    Int.negSucc 173669, Int.negSucc 96157, Int.ofNat 473593, Int.ofNat 309609, Int.negSucc 748914, Int.negSucc 254259, Int.ofNat 151411, Int.ofNat 682981,
    Int.negSucc 10357, Int.negSucc 409026, Int.negSucc 158435, Int.negSucc 199246, Int.ofNat 613130, Int.ofNat 419705, Int.negSucc 1107332, Int.negSucc 9068,
    Int.ofNat 1253604, Int.negSucc 946477, Int.negSucc 230513, Int.ofNat 861300, Int.negSucc 643734, Int.ofNat 149161, Int.ofNat 150036, Int.negSucc 198552,
    Int.ofNat 134004, Int.negSucc 65088, Int.ofNat 24918, Int.negSucc 7825, Int.ofNat 2060, Int.negSucc 460, Int.ofNat 88, Int.negSucc 14,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 156015, Int.ofNat 41880, Int.ofNat 305724, Int.ofNat 85050, Int.negSucc 243635, Int.negSucc 93195, Int.ofNat 283068, Int.ofNat 240795,
    Int.negSucc 152019, Int.negSucc 247648, Int.ofNat 96808, Int.ofNat 325302, Int.ofNat 33638, Int.negSucc 281296, Int.negSucc 316327, Int.ofNat 309346,
    Int.ofNat 64811, Int.ofNat 98831, Int.negSucc 343664, Int.negSucc 206446, Int.ofNat 551410, Int.ofNat 146946, Int.negSucc 134852, Int.negSucc 449498,
    Int.ofNat 33513, Int.ofNat 270638, Int.ofNat 68333, Int.ofNat 215309, Int.negSucc 498890, Int.negSucc 294432, Int.ofNat 894841, Int.negSucc 163069,
    Int.negSucc 798499, Int.ofNat 724648, Int.ofNat 35221, Int.negSucc 511490, Int.ofNat 426945, Int.negSucc 124016, Int.negSucc 76221, Int.ofNat 118294,
    Int.negSucc 83166, Int.ofNat 41261, Int.negSucc 16019, Int.ofNat 5083, Int.negSucc 1349, Int.ofNat 303, Int.negSucc 58, Int.ofNat 9,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 56686, Int.negSucc 16425, Int.negSucc 112289, Int.negSucc 30033, Int.ofNat 88935, Int.ofNat 31035, Int.negSucc 105375, Int.negSucc 85782,
    Int.ofNat 57635, Int.ofNat 87839, Int.negSucc 39170, Int.negSucc 117807, Int.negSucc 6837, Int.ofNat 102516, Int.ofNat 117163, Int.negSucc 126977,
    Int.negSucc 3131, Int.negSucc 49067, Int.ofNat 133723, Int.ofNat 72939, Int.negSucc 215848, Int.negSucc 43996, Int.ofNat 61074, Int.ofNat 158068,
    Int.negSucc 22827, Int.negSucc 94520, Int.negSucc 10883, Int.negSucc 108085, Int.ofNat 212575, Int.ofNat 109660, Int.negSucc 377727, Int.ofNat 122290,
    Int.ofNat 269968, Int.negSucc 293355, Int.ofNat 32280, Int.ofNat 158376, Int.negSucc 151178, Int.ofNat 53456, Int.ofNat 18137, Int.negSucc 36802,
    Int.ofNat 27284, Int.negSucc 13889, Int.ofNat 5481, Int.negSucc 1760, Int.ofNat 471, Int.negSucc 107, Int.ofNat 20, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 756, Int.ofNat 1162, Int.ofNat 2367, Int.negSucc 266, Int.negSucc 1462, Int.ofNat 1728, Int.ofNat 3292, Int.negSucc 139,
    Int.negSucc 2559, Int.ofNat 439, Int.ofNat 3527, Int.ofNat 1295, Int.negSucc 3932, Int.negSucc 1654, Int.negSucc 3168, Int.ofNat 12430,
    Int.negSucc 14887, Int.ofNat 10077, Int.negSucc 8171, Int.ofNat 683, Int.ofNat 13869, Int.negSucc 5240, Int.negSucc 11214, Int.ofNat 2860,
    Int.ofNat 7624, Int.negSucc 1458, Int.negSucc 9764, Int.ofNat 22796, Int.negSucc 25088, Int.negSucc 4595, Int.ofNat 45008, Int.negSucc 48513,
    Int.ofNat 10522, Int.ofNat 27352, Int.negSucc 34609, Int.ofNat 18410, Int.negSucc 703, Int.negSucc 7210, Int.ofNat 7032, Int.negSucc 4183,
    Int.ofNat 1846, Int.negSucc 642, Int.ofNat 180, Int.negSucc 41, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15372, Int.ofNat 3619, Int.ofNat 29726, Int.ofNat 8724, Int.negSucc 23902, Int.negSucc 10267, Int.ofNat 26961, Int.ofNat 24363,
    Int.negSucc 14099, Int.negSucc 25202, Int.ofNat 8039, Int.ofNat 32171, Int.ofNat 5298, Int.negSucc 27508, Int.negSucc 30445, Int.ofNat 25372,
    Int.ofNat 13350, Int.ofNat 5602, Int.negSucc 31058, Int.negSucc 21142, Int.ofNat 49377, Int.ofNat 16241, Int.negSucc 6805, Int.negSucc 47811,
    Int.ofNat 458, Int.ofNat 27656, Int.ofNat 11294, Int.ofNat 11565, Int.negSucc 39361, Int.negSucc 26184, Int.ofNat 67565, Int.ofNat 6984,
    Int.negSucc 84688, Int.ofNat 58730, Int.ofNat 20952, Int.negSucc 60574, Int.ofNat 43174, Int.negSucc 8764, Int.negSucc 11255, Int.ofNat 14033,
    Int.negSucc 9309, Int.ofNat 4480, Int.negSucc 1704, Int.ofNat 532, Int.negSucc 139, Int.ofNat 31, Int.negSucc 5, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13344, Int.negSucc 3365, Int.negSucc 26023, Int.negSucc 7411, Int.ofNat 20823, Int.ofNat 8390, Int.negSucc 23867, Int.negSucc 20831,
    Int.ofNat 12680, Int.ofNat 21479, Int.negSucc 7715, Int.negSucc 27854, Int.negSucc 3608, Int.ofNat 23932, Int.ofNat 26839, Int.negSucc 24713,
    Int.negSucc 7810, Int.negSucc 7316, Int.ofNat 28638, Int.ofNat 17904, Int.negSucc 45623, Int.negSucc 12461, Int.ofNat 8197, Int.ofNat 40506,
    Int.negSucc 2393, Int.negSucc 23199, Int.negSucc 7353, Int.negSucc 15454, Int.ofNat 39895, Int.ofNat 23192, Int.negSucc 68235, Int.ofNat 5442,
    Int.ofNat 69837, Int.negSucc 56482, Int.negSucc 9942, Int.ofNat 47558, Int.negSucc 36758, Int.ofNat 9146, Int.ofNat 8019, Int.negSucc 11049,
    Int.ofNat 7544, Int.negSucc 3687, Int.ofNat 1417, Int.negSucc 446, Int.ofNat 117, Int.negSucc 26, Int.ofNat 5, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc3_p8 : List (List Int) := [
  [
    Int.negSucc 7654, Int.ofNat 1973, Int.ofNat 14973, Int.ofNat 4218, Int.negSucc 11961, Int.negSucc 4707, Int.ofNat 13785, Int.ofNat 11884,
    Int.negSucc 7363, Int.negSucc 12239, Int.ofNat 4575, Int.ofNat 15961, Int.ofNat 1867, Int.negSucc 13733, Int.negSucc 15484, Int.ofNat 14737,
    Int.ofNat 3680, Int.ofNat 4736, Int.negSucc 16801, Int.negSucc 10163, Int.ofNat 26744, Int.ofNat 6763, Int.negSucc 5098, Int.negSucc 23092,
    Int.ofNat 1836, Int.ofNat 13098, Int.ofNat 3721, Int.ofNat 10008, Int.negSucc 24120, Int.negSucc 13310, Int.ofNat 41020, Int.negSucc 5453,
    Int.negSucc 39256, Int.ofNat 33444, Int.ofNat 4071, Int.negSucc 26265, Int.ofNat 20924, Int.negSucc 5543, Int.negSucc 4254, Int.ofNat 6113,
    Int.negSucc 4220, Int.ofNat 2074, Int.negSucc 800, Int.ofNat 253, Int.negSucc 66, Int.ofNat 15, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3500, Int.negSucc 911, Int.negSucc 6857, Int.negSucc 1921, Int.ofNat 5473, Int.ofNat 2129, Int.negSucc 6324, Int.negSucc 5419,
    Int.ofNat 3387, Int.ofNat 5578, Int.negSucc 2125, Int.negSucc 7294, Int.negSucc 808, Int.ofNat 6280, Int.ofNat 7101, Int.negSucc 6869,
    Int.negSucc 1494, Int.negSucc 2297, Int.ofNat 7775, Int.ofNat 4618, Int.negSucc 12360, Int.negSucc 2994, Int.ofNat 2404, Int.ofNat 10542,
    Int.negSucc 958, Int.negSucc 5930, Int.negSucc 1591, Int.negSucc 4843, Int.ofNat 11325, Int.ofNat 6066, Int.negSucc 19163, Int.ofNat 3016,
    Int.ofNat 17756, Int.negSucc 15510, Int.negSucc 1504, Int.ofNat 11783, Int.negSucc 9528, Int.ofNat 2597, Int.ofNat 1870, Int.negSucc 2745,
    Int.ofNat 1905, Int.negSucc 939, Int.ofNat 363, Int.negSucc 114, Int.ofNat 30, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1358, Int.ofNat 355, Int.ofNat 2663, Int.ofNat 744, Int.negSucc 2125, Int.negSucc 821, Int.ofNat 2459, Int.ofNat 2100,
    Int.negSucc 1318, Int.negSucc 2161, Int.ofNat 831, Int.ofNat 2830, Int.ofNat 304, Int.negSucc 2436, Int.negSucc 2760, Int.ofNat 2693,
    Int.ofNat 539, Int.ofNat 921, Int.negSucc 3038, Int.negSucc 1785, Int.ofNat 4824, Int.ofNat 1139, Int.negSucc 944, Int.negSucc 4091,
    Int.ofNat 399, Int.ofNat 2286, Int.ofNat 595, Int.ofNat 1937, Int.negSucc 4460, Int.negSucc 2345, Int.ofNat 7516, Int.negSucc 1277,
    Int.negSucc 6847, Int.ofNat 6059, Int.ofNat 513, Int.negSucc 4527, Int.ofNat 3689, Int.negSucc 1020, Int.negSucc 711, Int.ofNat 1055,
    Int.negSucc 734, Int.ofNat 362, Int.negSucc 140, Int.ofNat 44, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 461, Int.negSucc 120, Int.negSucc 904, Int.negSucc 252, Int.ofNat 721, Int.ofNat 278, Int.negSucc 835, Int.negSucc 712,
    Int.ofNat 448, Int.ofNat 732, Int.negSucc 283, Int.negSucc 960, Int.negSucc 101, Int.ofNat 827, Int.ofNat 937, Int.negSucc 919,
    Int.negSucc 175, Int.negSucc 318, Int.ofNat 1035, Int.ofNat 604, Int.negSucc 1642, Int.negSucc 382, Int.ofNat 321, Int.ofNat 1389,
    Int.negSucc 141, Int.negSucc 772, Int.negSucc 198, Int.negSucc 667, Int.ofNat 1525, Int.ofNat 793, Int.negSucc 2563, Int.ofNat 451,
    Int.ofNat 2316, Int.negSucc 2062, Int.negSucc 163, Int.ofNat 1528, Int.negSucc 1250, Int.ofNat 348, Int.ofNat 238, Int.negSucc 356,
    Int.ofNat 248, Int.negSucc 122, Int.ofNat 47, Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 139, Int.ofNat 36, Int.ofNat 273, Int.ofNat 76, Int.negSucc 217, Int.negSucc 83, Int.ofNat 252, Int.ofNat 215,
    Int.negSucc 135, Int.negSucc 221, Int.ofNat 85, Int.ofNat 290, Int.ofNat 30, Int.negSucc 249, Int.negSucc 283, Int.ofNat 278,
    Int.ofNat 52, Int.ofNat 97, Int.negSucc 313, Int.negSucc 182, Int.ofNat 496, Int.ofNat 114, Int.negSucc 96, Int.negSucc 419,
    Int.ofNat 43, Int.ofNat 232, Int.ofNat 59, Int.ofNat 203, Int.negSucc 462, Int.negSucc 238, Int.ofNat 775, Int.negSucc 138,
    Int.negSucc 698, Int.ofNat 623, Int.ofNat 48, Int.negSucc 460, Int.ofNat 377, Int.negSucc 105, Int.negSucc 71, Int.ofNat 107,
    Int.negSucc 75, Int.ofNat 37, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 37, Int.negSucc 9, Int.negSucc 74, Int.negSucc 20, Int.ofNat 59, Int.ofNat 22, Int.negSucc 68, Int.negSucc 58,
    Int.ofNat 36, Int.ofNat 60, Int.negSucc 23, Int.negSucc 78, Int.negSucc 8, Int.ofNat 67, Int.ofNat 76, Int.negSucc 75,
    Int.negSucc 14, Int.negSucc 26, Int.ofNat 85, Int.ofNat 49, Int.negSucc 134, Int.negSucc 31, Int.ofNat 26, Int.ofNat 114,
    Int.negSucc 11, Int.negSucc 63, Int.negSucc 16, Int.negSucc 55, Int.ofNat 125, Int.ofNat 64, Int.negSucc 210, Int.ofNat 37,
    Int.ofNat 189, Int.negSucc 169, Int.negSucc 13, Int.ofNat 125, Int.negSucc 102, Int.ofNat 28, Int.ofNat 19, Int.negSucc 29,
    Int.ofNat 20, Int.negSucc 10, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9, Int.ofNat 2, Int.ofNat 18, Int.ofNat 5, Int.negSucc 14, Int.negSucc 5, Int.ofNat 16, Int.ofNat 14,
    Int.negSucc 9, Int.negSucc 14, Int.ofNat 5, Int.ofNat 19, Int.ofNat 2, Int.negSucc 16, Int.negSucc 18, Int.ofNat 18,
    Int.ofNat 3, Int.ofNat 6, Int.negSucc 20, Int.negSucc 12, Int.ofNat 33, Int.ofNat 7, Int.negSucc 6, Int.negSucc 28,
    Int.ofNat 2, Int.ofNat 15, Int.ofNat 3, Int.ofNat 13, Int.negSucc 30, Int.negSucc 15, Int.ofNat 51, Int.negSucc 9,
    Int.negSucc 46, Int.ofNat 41, Int.ofNat 3, Int.negSucc 30, Int.ofNat 25, Int.negSucc 7, Int.negSucc 4, Int.ofNat 7,
    Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2, Int.negSucc 0, Int.negSucc 4, Int.negSucc 1, Int.ofNat 3, Int.ofNat 1, Int.negSucc 3, Int.negSucc 3,
    Int.ofNat 2, Int.ofNat 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 0, Int.ofNat 3, Int.ofNat 4, Int.negSucc 4,
    Int.negSucc 0, Int.negSucc 1, Int.ofNat 4, Int.ofNat 2, Int.negSucc 7, Int.negSucc 1, Int.ofNat 1, Int.ofNat 6,
    Int.negSucc 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 3, Int.ofNat 6, Int.ofNat 3, Int.negSucc 11, Int.ofNat 2,
    Int.ofNat 10, Int.negSucc 9, Int.negSucc 0, Int.ofNat 6, Int.negSucc 5, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_btenc3_p9 : List (List Int) := [
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHA_btenc3_M : List (List Int) := st_LHA_btenc3_p0 ++ st_LHA_btenc3_p1 ++ st_LHA_btenc3_p2 ++ st_LHA_btenc3_p3 ++ st_LHA_btenc3_p4 ++ st_LHA_btenc3_p5 ++ st_LHA_btenc3_p6 ++ st_LHA_btenc3_p7 ++ st_LHA_btenc3_p8 ++ st_LHA_btenc3_p9
def st_LHA_btenc3 : List (List Int) × Nat := (st_LHA_btenc3_M, 2133529970)
theorem cert_LHA_btenc3 :
    bTube2DEq (fStageBTenChunk false false 12 4 raw_sep_bL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_btenc3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
