import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_C2a1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_ccc2_p0 : List (List Int) := [
  [
    Int.ofNat 72491224618418485, Int.negSucc 125113370537718257, Int.ofNat 77227654066898158, Int.negSucc 27233485984031525, Int.negSucc 3836565614492035, Int.ofNat 11840633835845958, Int.negSucc 6453439948758913, Int.negSucc 418137660137820,
    Int.ofNat 3039778764254979, Int.negSucc 2100102136862499, Int.ofNat 400590666789232, Int.ofNat 463214725003380, Int.negSucc 501090163231508, Int.ofNat 267833177539647, Int.negSucc 96181776685506, Int.ofNat 27625133675460,
    Int.negSucc 8093448138107, Int.ofNat 2129861538577, Int.negSucc 28873602174, Int.negSucc 247103985625, Int.ofNat 9130788083, Int.ofNat 81176192814, Int.negSucc 29273559337, Int.negSucc 7737730241,
    Int.ofNat 3080279040, Int.ofNat 6619189237, Int.ofNat 4473949469, Int.negSucc 16226277806, Int.ofNat 10460370379, Int.ofNat 307382693, Int.negSucc 14053388857, Int.ofNat 13047693015,
    Int.ofNat 1322887499, Int.negSucc 8113879204, Int.ofNat 12196681056, Int.negSucc 1397783212, Int.negSucc 16728019274, Int.ofNat 4633236997, Int.ofNat 13544861426, Int.negSucc 3139246489,
    Int.negSucc 8078502805, Int.ofNat 1126229073, Int.ofNat 3870130796, Int.negSucc 90179751, Int.negSucc 1559448647, Int.negSucc 202403954, Int.ofNat 520682374, Int.ofNat 181363926,
    Int.negSucc 124412249, Int.negSucc 88831418, Int.ofNat 9588622, Int.ofNat 24815184, Int.ofNat 6534211, Int.negSucc 2185977, Int.negSucc 2785595, Int.negSucc 758674,
    Int.ofNat 299434, Int.ofNat 182668, Int.ofNat 92288, Int.ofNat 2099, Int.negSucc 15796, Int.negSucc 3100, Int.negSucc 3863, Int.ofNat 829,
    Int.negSucc 172, Int.ofNat 243, Int.ofNat 10, Int.ofNat 23, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9009913334838202, Int.negSucc 21733845565762062, Int.ofNat 28874315281147238, Int.negSucc 31464566606017489, Int.ofNat 25289964512893145, Int.negSucc 13368325063510167, Int.ofNat 2419130784466235, Int.ofNat 3072446709927818,
    Int.negSucc 3357721229082744, Int.ofNat 1437526051511481, Int.ofNat 135028439408807, Int.negSucc 618852009742865, Int.ofNat 455539547778113, Int.negSucc 198105715184834, Int.ofNat 58988551545149, Int.negSucc 14829265920042,
    Int.ofNat 4487395475563, Int.negSucc 1090599046502, Int.negSucc 191407819140, Int.ofNat 208858587507, Int.ofNat 20966564395, Int.negSucc 53272350403, Int.negSucc 18184272549, Int.ofNat 52801098428,
    Int.negSucc 23207649090, Int.negSucc 7469947901, Int.ofNat 24834318921, Int.negSucc 27059117353, Int.ofNat 12830732320, Int.ofNat 7663040, Int.negSucc 23466681181, Int.ofNat 25147981898,
    Int.negSucc 277772446, Int.negSucc 14869218158, Int.ofNat 26153169197, Int.negSucc 4032934144, Int.negSucc 34435002625, Int.ofNat 10169827699, Int.ofNat 27613967861, Int.negSucc 6839035721,
    Int.negSucc 16431916537, Int.ofNat 2558759474, Int.ofNat 7877733961, Int.negSucc 334961036, Int.negSucc 3180772023, Int.negSucc 328726162, Int.ofNat 1061705088, Int.ofNat 327300163,
    Int.negSucc 248572601, Int.negSucc 165667309, Int.ofNat 13954146, Int.ofNat 49116269, Int.ofNat 15294678, Int.negSucc 5895726, Int.negSucc 5335231, Int.negSucc 1231618,
    Int.ofNat 346795, Int.ofNat 501031, Int.ofNat 140194, Int.ofNat 2328, Int.negSucc 19364, Int.negSucc 16494, Int.negSucc 1711, Int.negSucc 1066,
    Int.ofNat 721, Int.ofNat 128, Int.ofNat 125, Int.ofNat 19, Int.ofNat 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 134368098275422499, Int.ofNat 233007812474308563, Int.negSucc 146137022366382717, Int.ofNat 53535275307204707, Int.ofNat 6671938990582382, Int.negSucc 25014853607449034, Int.ofNat 16903583211166291, Int.negSucc 3506407637133867,
    Int.negSucc 3449629020676732, Int.ofNat 3586072512357934, Int.negSucc 1283075815179903, Int.negSucc 300247411077987, Int.ofNat 630638725404724, Int.negSucc 394667134957383, Int.ofNat 154108955720173, Int.negSucc 45098518082881,
    Int.ofNat 12708987156034, Int.negSucc 3627798991619, Int.ofNat 408328639456, Int.ofNat 282770394119, Int.negSucc 68068005163, Int.negSucc 66759371996, Int.ofNat 10473539562, Int.ofNat 52130031287,
    Int.negSucc 33581745412, Int.negSucc 4351728566, Int.ofNat 27237936271, Int.negSucc 28543806811, Int.ofNat 12510673498, Int.negSucc 220359025, Int.negSucc 22484955102, Int.ofNat 25250553423,
    Int.negSucc 1315684741, Int.negSucc 13979335157, Int.ofNat 26405420335, Int.negSucc 5500224368, Int.negSucc 34127677286, Int.ofNat 11520161903, Int.ofNat 27262905501, Int.negSucc 7734070508,
    Int.negSucc 16243094239, Int.ofNat 3026305911, Int.ofNat 7818046330, Int.negSucc 537582920, Int.negSucc 3176610830, Int.negSucc 254163086, Int.ofNat 1070643104, Int.ofNat 304861628,
    Int.negSucc 255451476, Int.negSucc 161134326, Int.ofNat 16743575, Int.ofNat 49108161, Int.ofNat 14642698, Int.negSucc 6261581, Int.negSucc 5262466, Int.negSucc 1136763,
    Int.ofNat 356579, Int.ofNat 503344, Int.ofNat 132349, Int.ofNat 432, Int.negSucc 19305, Int.negSucc 16597, Int.negSucc 1285, Int.negSucc 1178,
    Int.ofNat 801, Int.ofNat 94, Int.ofNat 133, Int.ofNat 15, Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25633649715555718, Int.ofNat 59874470349721337, Int.negSucc 76185243574211827, Int.ofNat 81225718855241521, Int.negSucc 64975013294452369, Int.ofNat 34742804916921912, Int.negSucc 6866168790074282, Int.negSucc 7537238854706575,
    Int.ofNat 8812735279180002, Int.negSucc 4209109507865558, Int.ofNat 147385872619122, Int.ofNat 1296675353989311, Int.negSucc 1054328528365034, Int.ofNat 477197212402472, Int.negSucc 142813077882572, Int.ofNat 33772813553136,
    Int.negSucc 9744358411440, Int.ofNat 2687231155445, Int.ofNat 298965236005, Int.negSucc 560831976710, Int.ofNat 24641170593, Int.ofNat 163353994136, Int.negSucc 59681480941, Int.negSucc 14371794579,
    Int.ofNat 4783588442, Int.ofNat 15689798098, Int.ofNat 5796184869, Int.negSucc 32086522928, Int.ofNat 23327129044, Int.negSucc 2918413178, Int.negSucc 26066343490, Int.ofNat 28067998728,
    Int.negSucc 238329784, Int.negSucc 14607832673, Int.ofNat 25009374137, Int.negSucc 6500384301, Int.negSucc 32399164279, Int.ofNat 12876539801, Int.ofNat 25942549085, Int.negSucc 8717084847,
    Int.negSucc 15546800373, Int.ofNat 3536770342, Int.ofNat 7548840530, Int.negSucc 739266309, Int.negSucc 3106318281, Int.negSucc 199175824, Int.ofNat 1071214538, Int.ofNat 301426081,
    Int.negSucc 272686470, Int.negSucc 165282491, Int.ofNat 29648891, Int.ofNat 49078914, Int.ofNat 10501823, Int.negSucc 4961920, Int.negSucc 5450848, Int.negSucc 1301580,
    Int.ofNat 699662, Int.ofNat 335871, Int.ofNat 170772, Int.negSucc 1111, Int.negSucc 33611, Int.negSucc 4654, Int.negSucc 7545, Int.ofNat 1860,
    Int.negSucc 336, Int.ofNat 472, Int.ofNat 16, Int.ofNat 43, Int.ofNat 1, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 110503809150901734, Int.negSucc 193713536574391754, Int.ofNat 125653599239457855, Int.negSucc 48918057789337641, Int.negSucc 6641442809782014, Int.ofNat 29226977225205124, Int.negSucc 26158806156040738, Int.ofNat 13117294213923548,
    Int.negSucc 2330727183674221, Int.negSucc 2192395461256747, Int.ofNat 2283915663664729, Int.negSucc 1038681167414759, Int.ofNat 168727833693183, Int.ofNat 94996199132008, Int.negSucc 77987999306248, Int.ofNat 27162210144050,
    Int.negSucc 5944164886153, Int.ofNat 1675849251364, Int.negSucc 754080424455, Int.ofNat 120692485099, Int.ofNat 104953867446, Int.negSucc 46450432784, Int.negSucc 34592901150, Int.ofNat 52663404019,
    Int.negSucc 21869006882, Int.negSucc 2227383692, Int.ofNat 18434222404, Int.negSucc 27081659325, Int.ofNat 16998881192, Int.negSucc 5167693040, Int.negSucc 19982109311, Int.ofNat 27625524186,
    Int.negSucc 4977237190, Int.negSucc 11601487186, Int.ofNat 26876979831, Int.negSucc 10450944385, Int.negSucc 32341860074, Int.ofNat 16254611518, Int.ofNat 25455637018, Int.negSucc 10927920400,
    Int.negSucc 15272522166, Int.ofNat 4723169596, Int.ofNat 7489452767, Int.negSucc 1289233894, Int.negSucc 3128872270, Int.ofNat 30284842, Int.ofNat 1097213234, Int.ofNat 216562554,
    Int.negSucc 281225131, Int.negSucc 142519747, Int.ofNat 28289041, Int.ofNat 48571371, Int.ofNat 11629264, Int.negSucc 7450766, Int.negSucc 4905044, Int.negSucc 800163,
    Int.ofNat 399662, Int.ofNat 501709, Int.ofNat 108209, Int.negSucc 11263, Int.negSucc 17299, Int.negSucc 16338, Int.negSucc 729, Int.negSucc 814,
    Int.ofNat 680, Int.ofNat 142, Int.ofNat 100, Int.ofNat 18, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 34252791118561149, Int.negSucc 78726698099817007, Int.ofNat 98171386036126751, Int.negSucc 104244456918242730, Int.ofNat 84515089202127951, Int.negSucc 47044639272380936, Int.ofNat 11314306015589484, Int.ofNat 8515288852274367,
    Int.negSucc 11766572623036244, Int.ofNat 6688989153338458, Int.negSucc 1378057039949453, Int.negSucc 986226413656736, Int.ofNat 1102169422104945, Int.negSucc 556196867719816, Int.ofNat 174331509621047, Int.negSucc 38288678902188,
    Int.ofNat 9362401526156, Int.negSucc 3053920742478, Int.ofNat 161478515809, Int.ofNat 459900564804, Int.negSucc 97144592107, Int.negSucc 94673717259, Int.ofNat 26024471436, Int.ofNat 55269536674,
    Int.negSucc 42240690827, Int.ofNat 3001297827, Int.ofNat 20957392632, Int.negSucc 28000258759, Int.ofNat 17177922288, Int.negSucc 7603944139, Int.negSucc 16996208878, Int.ofNat 28397100629,
    Int.negSucc 7721658370, Int.negSucc 9318420926, Int.ofNat 26678103449, Int.negSucc 14184848943, Int.negSucc 30355645405, Int.ofNat 19641939156, Int.ofNat 23603260171, Int.negSucc 13180401873,
    Int.negSucc 14246662574, Int.ofNat 5917664162, Int.ofNat 7096036373, Int.negSucc 1817749171, Int.negSucc 3033265559, Int.ofNat 228736381, Int.ofNat 1098952137, Int.ofNat 155923870,
    Int.negSucc 298510819, Int.negSucc 129421596, Int.ofNat 38525334, Int.ofNat 47200917, Int.ofNat 8638607, Int.negSucc 7592895, Int.negSucc 4733106, Int.negSucc 667746,
    Int.ofNat 537282, Int.ofNat 450372, Int.ofNat 91690, Int.negSucc 9107, Int.negSucc 22312, Int.negSucc 13828, Int.negSucc 483, Int.negSucc 903,
    Int.ofNat 849, Int.ofNat 51, Int.ofNat 124, Int.ofNat 7, Int.ofNat 7, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 84519977288561905, Int.ofNat 150736806027717834, Int.negSucc 103010101754419546, Int.ofNat 44141008204218075, Int.ofNat 5063117212494250, Int.negSucc 31149260750930905, Int.ofNat 33464428578346683, Int.negSucc 21707350509184928,
    Int.ofNat 7939647078477562, Int.ofNat 558763926564113, Int.negSucc 3014963023867815, Int.ofNat 2223987160083367, Int.negSucc 910546201322770, Int.ofNat 187394228089865, Int.ofNat 8717225634450, Int.negSucc 12727388755280,
    Int.ofNat 296191455306, Int.ofNat 326975415378, Int.ofNat 910212875373, Int.negSucc 528828375593, Int.negSucc 53724456682, Int.ofNat 148684320825, Int.negSucc 32330854929, Int.negSucc 12632979114,
    Int.negSucc 9047987165, Int.ofNat 24680499779, Int.negSucc 427223604, Int.negSucc 30456835916, Int.ofNat 26911219321, Int.negSucc 11804005912, Int.negSucc 17097901281, Int.ofNat 30587898616,
    Int.negSucc 9000793829, Int.negSucc 7742403799, Int.ofNat 24832315126, Int.negSucc 17586228633, Int.negSucc 26703581245, Int.ofNat 22882237528, Int.ofNat 20545609160, Int.negSucc 15386877224,
    Int.negSucc 12565746784, Int.ofNat 7108848462, Int.ofNat 6421400156, Int.negSucc 2351153329, Int.negSucc 2841543086, Int.ofNat 428020791, Int.ofNat 1078915986, Int.ofNat 97496381,
    Int.negSucc 317850629, Int.negSucc 117216312, Int.ofNat 53670577, Int.ofNat 44750978, Int.ofNat 3936499, Int.negSucc 6840428, Int.negSucc 4725709, Int.negSucc 553896,
    Int.ofNat 806899, Int.ofNat 287616, Int.ofNat 123217, Int.negSucc 19569, Int.negSucc 32039, Int.negSucc 3040, Int.negSucc 5937, Int.ofNat 2005,
    Int.negSucc 246, Int.ofNat 407, Int.ofNat 7, Int.ofNat 32, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 30525389358283584, Int.ofNat 71266636888845557, Int.negSucc 91549584360853127, Int.ofNat 100517476079182465, Int.negSucc 85129919650968721, Int.ofNat 51024297704256483, Int.negSucc 15747996831791178, Int.negSucc 6167408094846945,
    Int.ofNat 11999601120662621, Int.negSucc 8299796709615527, Int.ofNat 2948847957911598, Int.ofNat 89529243328093, Int.negSucc 777263296041142, Int.ofNat 485631311311560, Int.negSucc 161573778548696, Int.ofNat 29862319598973,
    Int.negSucc 4564704789565, Int.ofNat 2445689117499, Int.negSucc 764886572343, Int.negSucc 260881396038, Int.ofNat 219897268762, Int.ofNat 7765730615, Int.negSucc 58775062294, Int.ofNat 35723653891,
    Int.negSucc 15476782950, Int.ofNat 12356471867, Int.ofNat 435522396, Int.negSucc 23989367525, Int.ofNat 24662186356, Int.negSucc 16051541594, Int.negSucc 10226019410, Int.ofNat 29683336598,
    Int.negSucc 13881138700, Int.negSucc 3083648101, Int.ofNat 24248415559, Int.negSucc 22980098575, Int.negSucc 23163287384, Int.ofNat 27234246074, Int.ofNat 17303457140, Int.negSucc 18229175570,
    Int.negSucc 10742471946, Int.ofNat 8681585030, Int.ofNat 5684632845, Int.negSucc 3111547495, Int.negSucc 2626217321, Int.ofNat 755465237, Int.ofNat 1041678656, Int.negSucc 23612636,
    Int.negSucc 318646424, Int.negSucc 85069903, Int.ofNat 55891994, Int.ofNat 42633804, Int.ofNat 2659090, Int.negSucc 9001608, Int.negSucc 3750574, Int.negSucc 92208,
    Int.ofNat 565570, Int.ofNat 417786, Int.ofNat 50156, Int.negSucc 26963, Int.negSucc 17657, Int.negSucc 12333, Int.negSucc 25, Int.negSucc 103,
    Int.ofNat 513, Int.ofNat 162, Int.ofNat 58, Int.ofNat 16, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc2_p1 : List (List Int) := [
  [
    Int.ofNat 60841543161096982, Int.negSucc 111781146113631822, Int.ofNat 83549401403197668, Int.negSucc 43028753610502698, Int.ofNat 2093573590100659, Int.ofNat 25822282805520941, Int.negSucc 33791632241810720, Int.ofNat 25579692559623275,
    Int.negSucc 11655595079477520, Int.ofNat 1140183446812926, Int.ofNat 2990532851001476, Int.negSucc 2766587487837878, Int.ofNat 1321749041594316, Int.negSucc 350670396292865, Int.ofNat 28787899634687, Int.ofNat 4542003552532,
    Int.ofNat 5083389330222, Int.negSucc 3025730832328, Int.negSucc 641429721322, Int.ofNat 803667631049, Int.ofNat 12733003245, Int.negSucc 204729738141, Int.ofNat 34164879738, Int.ofNat 76477514006,
    Int.negSucc 51947016167, Int.ofNat 6936349478, Int.ofNat 8629117270, Int.negSucc 18704837133, Int.ofNat 19455939970, Int.negSucc 20156399612, Int.negSucc 1639912120, Int.ofNat 28230987159,
    Int.negSucc 18747098456, Int.ofNat 1693409873, Int.ofNat 22250616817, Int.negSucc 27863041409, Int.negSucc 17856508257, Int.ofNat 30943904129, Int.ofNat 12692551004, Int.negSucc 20637812615,
    Int.negSucc 8121103694, Int.ofNat 10042335887, Int.ofNat 4574215520, Int.negSucc 3784439036, Int.negSucc 2271282093, Int.ofNat 1048723045, Int.ofNat 970157249, Int.negSucc 133265874,
    Int.negSucc 321551564, Int.negSucc 53084705, Int.ofNat 64629809, Int.ofNat 36991769, Int.negSucc 497449, Int.negSucc 9137343, Int.negSucc 3299980, Int.ofNat 235015,
    Int.ofNat 602244, Int.ofNat 370098, Int.ofNat 21373, Int.negSucc 26325, Int.negSucc 18082, Int.negSucc 11902, Int.ofNat 1837, Int.negSucc 927,
    Int.ofNat 952, Int.negSucc 37, Int.ofNat 109, Int.negSucc 3, Int.ofNat 6, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 19404740234531748, Int.negSucc 47426431190361999, Int.ofNat 65788468156588837, Int.negSucc 77698251628819826, Int.ofNat 71413429821423436, Int.negSucc 48231507272590127, Int.ofNat 19974327865330432, Int.ofNat 897769437356941,
    Int.negSucc 9357282275832001, Int.ofNat 8427954623921098, Int.negSucc 4214118209135705, Int.ofNat 979815007326825, Int.ofNat 255821557985861, Int.negSucc 311322433275633, Int.ofNat 107579329845837, Int.negSucc 5939194176370,
    Int.negSucc 5086750294499, Int.negSucc 1671799196192, Int.ofNat 2203918082095, Int.negSucc 306905760806, Int.negSucc 344439094800, Int.ofNat 140533944737, Int.ofNat 50523130305, Int.negSucc 37288732083,
    Int.negSucc 27964469452, Int.ofNat 44903071187, Int.negSucc 15332746434, Int.negSucc 23587394759, Int.ofNat 28426916934, Int.negSucc 22208158969, Int.ofNat 387340032, Int.ofNat 26419144113,
    Int.negSucc 18963710912, Int.ofNat 5600339044, Int.ofNat 16127239677, Int.negSucc 31085386542, Int.negSucc 9261551657, Int.ofNat 33088983381, Int.ofNat 5913909634, Int.negSucc 22039323542,
    Int.negSucc 4312768488, Int.ofNat 10904208129, Int.ofNat 2912088782, Int.negSucc 4250987313, Int.negSucc 1695779742, Int.ofNat 1262848394, Int.ofNat 827899640, Int.negSucc 211964760,
    Int.negSucc 313638442, Int.negSucc 30783940, Int.ofNat 78505379, Int.ofNat 30947971, Int.negSucc 6776161, Int.negSucc 7352620, Int.negSucc 2946889, Int.ofNat 250775,
    Int.ofNat 916369, Int.ofNat 144723, Int.ofNat 54246, Int.negSucc 29633, Int.negSucc 31462, Int.ofNat 2202, Int.negSucc 4781, Int.ofNat 2327,
    Int.negSucc 267, Int.ofNat 328, Int.negSucc 9, Int.ofNat 21, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 41529820383817953, Int.ofNat 79588733974761342, Int.negSucc 67060025731438864, Int.ofNat 43234536387547770, Int.negSucc 12524517234553084, Int.negSucc 13979420351696106, Int.ofNat 26412625713316608, Int.negSucc 23653134352751030,
    Int.ofNat 12935238593534997, Int.negSucc 3013256002333516, Int.negSucc 1822828111262680, Int.ofNat 2343988086643754, Int.negSucc 1244471468212402, Int.ofNat 345112438769563, Int.negSucc 23566490224345, Int.negSucc 5165901915486,
    Int.negSucc 9931392168801, Int.ofNat 7031926942001, Int.negSucc 303172403242, Int.negSucc 1262141929999, Int.ofNat 383819724743, Int.ofNat 143759757204, Int.negSucc 109025211226, Int.ofNat 3839971673,
    Int.ofNat 8587899221, Int.ofNat 21603695399, Int.negSucc 27551879571, Int.negSucc 6416167783, Int.ofNat 25126142386, Int.negSucc 28343871292, Int.ofNat 10473685777, Int.ofNat 22577897785,
    Int.negSucc 23199738274, Int.ofNat 11029180258, Int.ofNat 11709880121, Int.negSucc 34045250236, Int.negSucc 1352238761, Int.ofNat 34337656102, Int.negSucc 599719110, Int.negSucc 22816830352,
    Int.negSucc 596778577, Int.ofNat 11546926388, Int.ofNat 1274800399, Int.negSucc 4722580086, Int.negSucc 1117753706, Int.ofNat 1547633804, Int.ofNat 667820861, Int.negSucc 350087390,
    Int.negSucc 280943778, Int.ofNat 17154622, Int.ofNat 73726417, Int.ofNat 23211950, Int.negSucc 7131225, Int.negSucc 8861092, Int.negSucc 1790880, Int.ofNat 848198,
    Int.ofNat 527227, Int.ofNat 264035, Int.negSucc 7751, Int.negSucc 44413, Int.negSucc 10231, Int.negSucc 8228, Int.ofNat 1092, Int.ofNat 388,
    Int.ofNat 302, Int.ofNat 152, Int.ofNat 14, Int.ofNat 13, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 7486816703055861, Int.ofNat 20844278619481370, Int.negSucc 34683288403465626, Int.ofNat 47415087016913761, Int.negSucc 50264218696508509, Int.ofNat 40408502195181074, Int.negSucc 22633641223891590, Int.ofNat 5555875651089196,
    Int.ofNat 4458571097493006, Int.negSucc 6651448436629057, Int.ofNat 4454271452442274, Int.negSucc 1714635053095576, Int.ofNat 236266031796691, Int.ofNat 107023179334390, Int.negSucc 37842267527064, Int.negSucc 21451851859689,
    Int.ofNat 15208286573328, Int.ofNat 947626409814, Int.negSucc 3961476335225, Int.ofNat 1113937058935, Int.ofNat 468930327101, Int.negSucc 392422175368, Int.ofNat 29643129081, Int.ofNat 98147552411,
    Int.negSucc 55747703424, Int.ofNat 6978855425, Int.negSucc 7095356633, Int.ofNat 1030390415, Int.ofNat 11337090398, Int.negSucc 26601282373, Int.ofNat 21666388876, Int.ofNat 13647727575,
    Int.negSucc 24740333805, Int.ofNat 17670059949, Int.ofNat 4217307677, Int.negSucc 35633865538, Int.ofNat 8819027977, Int.ofNat 33684836622, Int.negSucc 8564794787, Int.negSucc 22243187284,
    Int.ofNat 3987623575, Int.ofNat 11485481539, Int.negSucc 836876254, Int.negSucc 4888796504, Int.negSucc 312047944, Int.ofNat 1711447952, Int.ofNat 419219568, Int.negSucc 442055774,
    Int.negSucc 227591478, Int.ofNat 51002749, Int.ofNat 71141932, Int.ofNat 15764459, Int.negSucc 10367882, Int.negSucc 8163252, Int.negSucc 663762, Int.ofNat 876719,
    Int.ofNat 500502, Int.ofNat 235328, Int.negSucc 62128, Int.negSucc 26881, Int.negSucc 11333, Int.negSucc 8507, Int.ofNat 3821, Int.negSucc 1084,
    Int.ofNat 947, Int.negSucc 127, Int.ofNat 88, Int.negSucc 11, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 26622678342484862, Int.negSucc 53494608125285102, Int.ofNat 51066420654181035, Int.negSucc 40435495443730660, Int.ofNat 21110063336162098, Int.ofNat 27615711866860, Int.negSucc 13974393626155009, Int.ofNat 16755020323901978,
    Int.negSucc 11490581774265684, Int.ofNat 4473642679788776, Int.negSucc 56426391323548, Int.negSucc 1167985021401484, Int.ofNat 766887290752805, Int.negSucc 212848605610244, Int.negSucc 3294487569894, Int.ofNat 8492468346218,
    Int.ofNat 12764609897871, Int.negSucc 10162075835319, Int.ofNat 1350843262601, Int.ofNat 1550822246716, Int.negSucc 772109245575, Int.negSucc 35465710232, Int.ofNat 184640313420, Int.negSucc 68840252968,
    Int.negSucc 33532437106, Int.ofNat 53287168814, Int.negSucc 34017053247, Int.negSucc 655287012, Int.ofNat 16828863260, Int.negSucc 25242380094, Int.ofNat 23593866789, Int.ofNat 7674025450,
    Int.negSucc 20662728701, Int.ofNat 19012333968, Int.negSucc 6302950522, Int.negSucc 31198122515, Int.ofNat 20304384129, Int.ofNat 28190858452, Int.negSucc 17077293430, Int.negSucc 18682751317,
    Int.ofNat 8844080719, Int.ofNat 9925925084, Int.negSucc 3095747788, Int.negSucc 4418456666, Int.ofNat 560243605, Int.ofNat 1642069667, Int.ofNat 155256884, Int.negSucc 465334255,
    Int.negSucc 181049464, Int.ofNat 75504251, Int.ofNat 75606536, Int.ofNat 3277975, Int.negSucc 14492164, Int.negSucc 4435402, Int.negSucc 742431, Int.ofNat 866973,
    Int.ofNat 776927, Int.negSucc 63418, Int.ofNat 8592, Int.negSucc 30919, Int.negSucc 24633, Int.ofNat 7209, Int.negSucc 3820, Int.ofNat 2303,
    Int.negSucc 323, Int.ofNat 228, Int.negSucc 19, Int.ofNat 10, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1216272332107744, Int.negSucc 506107843176266, Int.ofNat 8666305689790254, Int.negSucc 19353923609799680, Int.ofNat 27526730884584012, Int.negSucc 28343252853431474, Int.ofNat 21030877181071541, Int.negSucc 9829719976605886,
    Int.ofNat 599463872361779, Int.ofNat 3527807538091211, Int.negSucc 3401301670579330, Int.ofNat 1729824750554725, Int.negSucc 475276710461213, Int.ofNat 41289005525364, Int.negSucc 16652601549634, Int.ofNat 36951938056728,
    Int.negSucc 18726906900320, Int.negSucc 1420518253371, Int.ofNat 5061095910979, Int.negSucc 1553206311566, Int.negSucc 455015002649, Int.ofNat 446242791587, Int.negSucc 60493660583, Int.negSucc 78108804798,
    Int.ofNat 39505242230, Int.ofNat 20982639177, Int.negSucc 45801369820, Int.ofNat 19865821634, Int.ofNat 6507483651, Int.negSucc 22607393316, Int.ofNat 31994427944, Int.negSucc 3701950407,
    Int.negSucc 18975683060, Int.ofNat 22646921364, Int.negSucc 14166216237, Int.negSucc 26144990283, Int.ofNat 28813230199, Int.ofNat 21260422826, Int.negSucc 23396464887, Int.negSucc 14084291357,
    Int.ofNat 12568707843, Int.ofNat 7904179154, Int.negSucc 4938827755, Int.negSucc 3836885428, Int.ofNat 1350331050, Int.ofNat 1594212121, Int.negSucc 140354091, Int.negSucc 524462869,
    Int.negSucc 86240507, Int.ofNat 111426451, Int.ofNat 51697192, Int.negSucc 4020674, Int.negSucc 12046745, Int.negSucc 5443178, Int.ofNat 699809, Int.ofNat 1213997,
    Int.ofNat 246195, Int.ofNat 92981, Int.negSucc 48657, Int.negSucc 41922, Int.negSucc 761, Int.negSucc 3741, Int.ofNat 1358, Int.ofNat 648,
    Int.ofNat 29, Int.ofNat 137, Int.negSucc 19, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15189360453087276, Int.ofNat 31908273636805443, Int.negSucc 34083338844354689, Int.ofNat 32007273727633403, Int.negSucc 23104524588038244, Int.ofNat 9849104202824418, Int.ofNat 2048383147798278, Int.negSucc 8097793869351179,
    Int.ofNat 7966510629510793, Int.negSucc 4670641333924894, Int.ofNat 1539640284841026, Int.negSucc 31309825114743, Int.negSucc 208066004919029, Int.ofNat 51950251960027, Int.ofNat 28560156296395, Int.negSucc 9958363260061,
    Int.negSucc 12719010465522, Int.ofNat 10189808490668, Int.negSucc 1145351338901, Int.negSucc 1860814383106, Int.ofNat 947418046711, Int.negSucc 31436736966, Int.negSucc 145924030015, Int.ofNat 69848371379,
    Int.negSucc 1668365285, Int.negSucc 14372749955, Int.negSucc 19901419455, Int.ofNat 29324243170, Int.negSucc 9788290187, Int.negSucc 13247039850, Int.ofNat 34599424551, Int.negSucc 15209374397,
    Int.negSucc 11420813746, Int.ofNat 22076630315, Int.negSucc 23741474323, Int.negSucc 15934972430, Int.ofNat 36390361234, Int.ofNat 10235315248, Int.negSucc 28464446376, Int.negSucc 6914767592,
    Int.ofNat 15609583114, Int.ofNat 4507254079, Int.negSucc 6564754711, Int.negSucc 2599575292, Int.ofNat 2111271552, Int.ofNat 1261785877, Int.negSucc 438498791, Int.negSucc 476430704,
    Int.ofNat 1926417, Int.ofNat 119588122, Int.ofNat 36461198, Int.negSucc 11230291, Int.negSucc 12403004, Int.negSucc 3398431, Int.ofNat 1518511, Int.ofNat 926748,
    Int.ofNat 178209, Int.ofNat 83472, Int.negSucc 96362, Int.negSucc 16259, Int.negSucc 714, Int.negSucc 6101, Int.ofNat 4788, Int.negSucc 1364,
    Int.ofNat 827, Int.negSucc 180, Int.ofNat 67, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5406508257189573, Int.negSucc 10114975110566473, Int.ofNat 6936057371857904, Int.negSucc 15223963993170, Int.negSucc 8894519905123982, Int.ofNat 15232873482916508, Int.negSucc 15492339978214506, Int.ofNat 10374446083156170,
    Int.negSucc 3849206197544236, Int.negSucc 465023587693503, Int.ofNat 1700468045790004, Int.negSucc 1175966399580693, Int.ofNat 433130344704676, Int.negSucc 92072248016075, Int.ofNat 37517605192824, Int.negSucc 36256210943576,
    Int.ofNat 15613119106012, Int.ofNat 2365776384508, Int.negSucc 4809473752711, Int.ofNat 1119622712084, Int.ofNat 657436732293, Int.negSucc 452877629224, Int.ofNat 78935770536, Int.ofNat 20454228920,
    Int.negSucc 27549130546, Int.ofNat 12618890068, Int.negSucc 18624089951, Int.ofNat 25084062085, Int.negSucc 15320525079, Int.negSucc 2446841885, Int.ofNat 30833651111, Int.negSucc 22709560824,
    Int.negSucc 2490248069, Int.ofNat 15794838719, Int.negSucc 29721146155, Int.negSucc 932033515, Int.ofNat 38797840187, Int.negSucc 4002661643, Int.negSucc 29581994661, Int.ofNat 2164412174,
    Int.ofNat 16513649822, Int.ofNat 84533305, Int.negSucc 7293757822, Int.negSucc 871249754, Int.ofNat 2569947805, Int.ofNat 725821047, Int.negSucc 654791829, Int.negSucc 360257783,
    Int.ofNat 71714155, Int.ofNat 113676358, Int.ofNat 24677981, Int.negSucc 19932335, Int.negSucc 11980894, Int.ofNat 544480, Int.ofNat 996068, Int.ofNat 682771,
    Int.ofNat 402443, Int.negSucc 184102, Int.negSucc 12871, Int.negSucc 12934, Int.negSucc 16019, Int.ofNat 9166, Int.negSucc 2884, Int.ofNat 1664,
    Int.negSucc 267, Int.ofNat 108, Int.negSucc 10, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p2 : List (List Int) := [
  [
    Int.ofNat 6808589290368175, Int.negSucc 14925418933994753, Int.ofNat 17912871376602254, Int.negSucc 20146232874668130, Int.ofNat 19012756519268502, Int.negSucc 13656815867710228, Int.ofNat 5975719884609089, Int.ofNat 625872509895111,
    Int.negSucc 3797067887578116, Int.ofNat 3689287719831699, Int.negSucc 2133209902859542, Int.ofNat 795663590624652, Int.negSucc 201715112584847, Int.ofNat 69551697891750, Int.negSucc 44636536452955, Int.ofNat 11859081739911,
    Int.ofNat 9104314184928, Int.negSucc 7660103420077, Int.ofNat 375731429940, Int.ofNat 1780328449105, Int.negSucc 661502404865, Int.negSucc 137391989079, Int.ofNat 184383796698, Int.negSucc 92558911656,
    Int.ofNat 21606877658, Int.ofNat 15904763877, Int.negSucc 28484062985, Int.ofNat 24248048798, Int.negSucc 17015073402, Int.ofNat 12114927005, Int.ofNat 20685003247, Int.negSucc 30984713629,
    Int.ofNat 8367197955, Int.ofNat 9087171782, Int.negSucc 31687285994, Int.ofNat 13803077967, Int.ofNat 35162636168, Int.negSucc 17664722832, Int.negSucc 25953057936, Int.ofNat 10911758779,
    Int.ofNat 14765623498, Int.negSucc 4264319803, Int.negSucc 6875947892, Int.ofNat 878742486, Int.ofNat 2646691767, Int.ofNat 165680764, Int.negSucc 791047441, Int.negSucc 233589994,
    Int.ofNat 148945216, Int.ofNat 100898104, Int.negSucc 2331376, Int.negSucc 21380729, Int.negSucc 6976210, Int.ofNat 511654, Int.ofNat 1455718, Int.ofNat 758884,
    Int.negSucc 7971, Int.negSucc 74370, Int.negSucc 20457, Int.negSucc 27526, Int.ofNat 3347, Int.ofNat 1634, Int.negSucc 593, Int.ofNat 1184,
    Int.negSucc 362, Int.ofNat 174, Int.negSucc 48, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5769143183866434, Int.ofNat 12117975974484318, Int.negSucc 12405216027215207, Int.ofNat 9780629416670956, Int.negSucc 3688190783452952, Int.negSucc 3270902721599087, Int.ofNat 7528213484876575, Int.negSucc 7581750043156414,
    Int.ofNat 4828094440640080, Int.negSucc 1818996013796068, Int.ofNat 117541701527299, Int.ofNat 295723121331527, Int.negSucc 172643576591189, Int.ofNat 50257345206975, Int.negSucc 26690151246611, Int.ofNat 25143141078034,
    Int.negSucc 10613899569577, Int.negSucc 1886555129487, Int.ofNat 3239987049995, Int.negSucc 406970753210, Int.negSucc 599391753410, Int.ofNat 197498089189, Int.ofNat 46466641322, Int.negSucc 45018013902,
    Int.ofNat 43180309250, Int.negSucc 40880721940, Int.negSucc 4595700333, Int.ofNat 37010734952, Int.negSucc 27304525595, Int.ofNat 18599887398, Int.ofNat 10275591949, Int.negSucc 30573419596,
    Int.ofNat 15783600806, Int.negSucc 1908373390, Int.negSucc 25848966581, Int.ofNat 28107926731, Int.ofNat 23442660035, Int.negSucc 29332350905, Int.negSucc 16631065081, Int.ofNat 18198188830,
    Int.ofNat 9940278389, Int.negSucc 7995144055, Int.negSucc 5109377059, Int.ofNat 2483501896, Int.ofNat 2235325163, Int.negSucc 401967338, Int.negSucc 786857621, Int.negSucc 81932697,
    Int.ofNat 198812947, Int.ofNat 74446937, Int.negSucc 27252156, Int.negSucc 18207647, Int.negSucc 2058537, Int.negSucc 39683, Int.ofNat 2092483, Int.ofNat 500555,
    Int.negSucc 322856, Int.ofNat 112060, Int.negSucc 97760, Int.negSucc 5896, Int.ofNat 14475, Int.negSucc 9930, Int.ofNat 6462, Int.negSucc 2213,
    Int.ofNat 858, Int.negSucc 230, Int.ofNat 60, Int.negSucc 12, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1553582560832441, Int.ofNat 3424421907954505, Int.negSucc 4787114508488991, Int.ofNat 7459768387522635, Int.negSucc 10190441249735852, Int.ofNat 10770880273080641, Int.negSucc 8197409037960335, Int.ofNat 3815462810848723,
    Int.negSucc 73242278806073, Int.negSucc 1594255882277861, Int.ofNat 1510089750894752, Int.negSucc 820356585264173, Int.ofNat 313287034240913, Int.negSucc 111533370725395, Int.ofNat 48470611287575, Int.negSucc 14179250118586,
    Int.negSucc 4189457119316, Int.ofNat 4937444782648, Int.negSucc 277494197691, Int.negSucc 1042912273319, Int.ofNat 187233586182, Int.ofNat 164336700757, Int.negSucc 10864206905, Int.negSucc 42290460546,
    Int.ofNat 7544490901, Int.negSucc 26597114653, Int.ofNat 29859048690, Int.ofNat 12837581002, Int.negSucc 29969685918, Int.ofNat 31346452044, Int.negSucc 6927455321, Int.negSucc 25285195693,
    Int.ofNat 23517443076, Int.negSucc 14095121236, Int.negSucc 16661461107, Int.ofNat 38551631381, Int.ofNat 8103151047, Int.negSucc 36409460493, Int.negSucc 4785480819, Int.ofNat 22679796765,
    Int.ofNat 3708944851, Int.negSucc 10651423457, Int.negSucc 2671929711, Int.ofNat 3898795637, Int.ofNat 1535963458, Int.negSucc 1054316485, Int.negSucc 656523336, Int.ofNat 162901456,
    Int.ofNat 183018944, Int.ofNat 11880555, Int.negSucc 20275981, Int.negSucc 15772232, Int.negSucc 4292607, Int.ofNat 4868426, Int.ofNat 699045, Int.negSucc 319165,
    Int.ofNat 370525, Int.negSucc 264431, Int.ofNat 6026, Int.ofNat 19903, Int.negSucc 21553, Int.ofNat 13471, Int.negSucc 4352, Int.ofNat 1584,
    Int.negSucc 329, Int.ofNat 64, Int.negSucc 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 4112223379768308, Int.negSucc 8821712536551799, Int.ofNat 9901880454866849, Int.negSucc 9889121606865858, Int.ofNat 7650405365949634, Int.negSucc 3564514178982858, Int.negSucc 621331879277673, Int.ofNat 3120019714885834,
    Int.negSucc 3408411178731804, Int.ofNat 2326790276053707, Int.negSucc 1091764290272363, Int.ofNat 356570240966755, Int.negSucc 91316904869449, Int.ofNat 25734062118893, Int.negSucc 471849062299, Int.negSucc 10657891501945,
    Int.ofNat 6634152334749, Int.ofNat 240437108800, Int.negSucc 1614915212874, Int.ofNat 287476958610, Int.ofNat 102649945358, Int.ofNat 127836172572, Int.negSucc 56442219461, Int.negSucc 104655863968,
    Int.ofNat 60902863053, Int.ofNat 5792970183, Int.ofNat 12095832387, Int.negSucc 13025136967, Int.negSucc 9573307461, Int.ofNat 35161175892, Int.negSucc 25805875048, Int.negSucc 13004540226,
    Int.ofNat 22458442657, Int.negSucc 23667826237, Int.ofNat 2090406377, Int.ofNat 40385613994, Int.negSucc 14129300240, Int.negSucc 35147186727, Int.ofNat 11429780246, Int.ofNat 21834194840,
    Int.negSucc 5119449953, Int.negSucc 10664273474, Int.ofNat 1172449728, Int.ofNat 4195007487, Int.ofNat 181253393, Int.negSucc 1262054893, Int.negSucc 297788737, Int.ofNat 233525214,
    Int.ofNat 138446481, Int.ofNat 2156062, Int.negSucc 37230246, Int.negSucc 13189854, Int.ofNat 5718820, Int.ofNat 1513574, Int.ofNat 134867, Int.ofNat 586779,
    Int.negSucc 347192, Int.negSucc 39629, Int.ofNat 31983, Int.negSucc 33915, Int.ofNat 15262, Int.negSucc 1648, Int.negSucc 255, Int.ofNat 819,
    Int.negSucc 389, Int.ofNat 153, Int.negSucc 46, Int.ofNat 12, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 927630310997114, Int.ofNat 2063060304409035, Int.negSucc 1933954396736967, Int.ofNat 260817971564537, Int.ofNat 2811247996097971, Int.negSucc 5520305477335571, Int.ofNat 6117829471161893, Int.negSucc 4484934382399560,
    Int.ofNat 2023815145829807, Int.negSucc 221462017130984, Int.negSucc 445679363303516, Int.ofNat 395966798120981, Int.negSucc 190644120809260, Int.ofNat 73974766068604, Int.negSucc 32544602892943, Int.ofNat 11915520313325,
    Int.ofNat 473997582366, Int.negSucc 2791275202862, Int.ofNat 706887960650, Int.ofNat 186801065318, Int.negSucc 17092655200, Int.ofNat 114443144040, Int.negSucc 254987157100, Int.ofNat 66714920498,
    Int.ofNat 112167329881, Int.negSucc 78403381614, Int.ofNat 12651035913, Int.ofNat 3204093291, Int.ofNat 2820161297, Int.ofNat 19805663237, Int.negSucc 36666224461, Int.ofNat 3087455175,
    Int.ofNat 16445748630, Int.negSucc 23783551463, Int.ofNat 19509928957, Int.ofNat 27795038085, Int.negSucc 31892882960, Int.negSucc 21877411387, Int.ofNat 23768520654, Int.ofNat 13777634756,
    Int.negSucc 11779740540, Int.negSucc 7293422440, Int.ofNat 4082151388, Int.ofNat 3245452051, Int.negSucc 825216285, Int.negSucc 1159426694, Int.negSucc 53244421, Int.ofNat 303412216,
    Int.ofNat 109596113, Int.negSucc 50611658, Int.negSucc 36378591, Int.ofNat 4175597, Int.ofNat 2730571, Int.ofNat 326941, Int.ofNat 1463971, Int.negSucc 431437,
    Int.negSucc 204515, Int.ofNat 114915, Int.negSucc 84184, Int.ofNat 20690, Int.ofNat 5502, Int.negSucc 5710, Int.ofNat 4017, Int.negSucc 1598,
    Int.ofNat 553, Int.negSucc 153, Int.ofNat 36, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2226058334661355, Int.ofNat 4771196848819651, Int.negSucc 5661275406314796, Int.ofNat 6695115859563848, Int.negSucc 6952305452759717, Int.ofNat 5645817953447083, Int.negSucc 2999906730719348, Int.ofNat 246017961694178,
    Int.ofNat 1397727232342913, Int.negSucc 1655344366180365, Int.ofNat 1124884466424491, Int.negSucc 529591763509961, Int.ofNat 188069675247889, Int.negSucc 57444100823813, Int.ofNat 14215145521599, Int.ofNat 1412417314468,
    Int.negSucc 3678881485668, Int.ofNat 944958281285, Int.ofNat 460029588007, Int.negSucc 381357522625, Int.ofNat 342018300106, Int.negSucc 263075231641, Int.negSucc 111894976279, Int.ofNat 286118174710,
    Int.negSucc 88960959622, Int.negSucc 94607754226, Int.ofNat 90973136922, Int.negSucc 13939348480, Int.negSucc 4268723936, Int.ofNat 4856078789, Int.negSucc 34012194958, Int.ofNat 22886626220,
    Int.ofNat 4613079158, Int.negSucc 22498017087, Int.ofNat 32267292446, Int.ofNat 11233990357, Int.negSucc 41122897550, Int.negSucc 5121985673, Int.ofNat 29679189875, Int.ofNat 3640521879,
    Int.negSucc 15364721730, Int.negSucc 2972229501, Int.ofNat 6073487219, Int.ofNat 1960827953, Int.negSucc 1795044055, Int.negSucc 955446255, Int.ofNat 348073536, Int.ofNat 320334420,
    Int.negSucc 24262030, Int.negSucc 59929332, Int.negSucc 7084369, Int.negSucc 709168, Int.ofNat 2787868, Int.ofNat 2777903, Int.negSucc 771287, Int.negSucc 137981,
    Int.ofNat 102298, Int.negSucc 133472, Int.ofNat 29802, Int.ofNat 5594, Int.negSucc 5665, Int.ofNat 4206, Int.negSucc 1089, Int.ofNat 184,
    Int.ofNat 46, Int.negSucc 44, Int.ofNat 19, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1882520116962322, Int.negSucc 4153935321955237, Int.ofNat 4659561911820100, Int.negSucc 4025726892241627, Int.ofNat 1800959187793242, Int.ofNat 1074437600191520, Int.negSucc 3071829473095934, Int.ofNat 3375833568724392,
    Int.negSucc 2386954628596541, Int.ofNat 1115592880375154, Int.negSucc 280500574416140, Int.negSucc 26453839498582, Int.ofNat 57844437253313, Int.negSucc 31967075432555, Int.ofNat 16670534168432, Int.negSucc 7717807639727,
    Int.ofNat 957468028699, Int.ofNat 1382544676961, Int.negSucc 852575237560, Int.ofNat 292461316808, Int.negSucc 45826585735, Int.negSucc 295297485564, Int.ofNat 336790079562, Int.ofNat 13067163559,
    Int.negSucc 226414365430, Int.ofNat 111415830376, Int.ofNat 69275695570, Int.negSucc 83342087336, Int.ofNat 22077468154, Int.ofNat 873625111, Int.negSucc 25641162319, Int.ofNat 29021882272,
    Int.negSucc 12500099383, Int.negSucc 6408426650, Int.ofNat 39230525000, Int.negSucc 15920794354, Int.negSucc 40318106352, Int.ofNat 18033022718, Int.ofNat 27838429938, Int.negSucc 10300807073,
    Int.negSucc 14851912637, Int.ofNat 3594451587, Int.ofNat 6387890426, Int.negSucc 551924745, Int.negSucc 2168034420, Int.negSucc 183333640, Int.ofNat 522266534, Int.ofNat 149883594,
    Int.negSucc 62530703, Int.negSucc 47134617, Int.negSucc 5810600, Int.ofNat 6878094, Int.ofNat 2586059, Int.ofNat 407788, Int.negSucc 199328, Int.negSucc 193902,
    Int.ofNat 47553, Int.negSucc 81701, Int.ofNat 30509, Int.ofNat 2196, Int.negSucc 6924, Int.ofNat 7044, Int.negSucc 3753, Int.ofNat 1636,
    Int.negSucc 580, Int.ofNat 174, Int.negSucc 45, Int.ofNat 10, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 359594702101665, Int.negSucc 805685652850271, Int.ofNat 1428757845461295, Int.negSucc 2988155702954055, Int.ofNat 4878673014448690, Int.negSucc 5706844269105938, Int.ofNat 4656967370357233, Int.negSucc 2344409963889191,
    Int.ofNat 183893068570355, Int.ofNat 883386228546309, Int.negSucc 924948334987471, Int.ofNat 548373965031704, Int.negSucc 225101729976837, Int.ofNat 71309254481799, Int.negSucc 19280315772223, Int.ofNat 2810033215635,
    Int.ofNat 1590552918612, Int.negSucc 1062612010777, Int.ofNat 739754764, Int.ofNat 358626387802, Int.negSucc 466381817615, Int.ofNat 270364409504, Int.ofNat 160146709171, Int.negSucc 289653494482,
    Int.ofNat 43116429850, Int.ofNat 165376543279, Int.negSucc 91222264072, Int.negSucc 48530099650, Int.ofNat 65639270807, Int.negSucc 31276687042, Int.negSucc 13326831157, Int.ofNat 30103522579,
    Int.negSucc 19805866521, Int.ofNat 13775705401, Int.ofNat 25758985593, Int.negSucc 39663135936, Int.negSucc 19987391580, Int.ofNat 35777752473, Int.ofNat 13056884858, Int.negSucc 20645310415,
    Int.negSucc 7646440311, Int.ofNat 8579629093, Int.ofNat 3887729280, Int.negSucc 2533789332, Int.negSucc 1607249589, Int.ofNat 436147533, Int.ofNat 496475667, Int.ofNat 7201197,
    Int.negSucc 98320262, Int.negSucc 22671332, Int.ofNat 4791936, Int.ofNat 4656584, Int.ofNat 3408206, Int.negSucc 1194519, Int.negSucc 260433, Int.ofNat 336410,
    Int.negSucc 341413, Int.ofNat 110786, Int.ofNat 1140, Int.negSucc 22998, Int.ofNat 20283, Int.negSucc 9737, Int.ofNat 3724, Int.negSucc 1111,
    Int.ofNat 260, Int.negSucc 43, Int.ofNat 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p3 : List (List Int) := [
  [
    Int.negSucc 1508350771501329, Int.ofNat 3628195980911450, Int.negSucc 5023726576400155, Int.ofNat 6101981282974300, Int.negSucc 5759323036904122, Int.ofNat 3730375630095345, Int.negSucc 898664201728607, Int.negSucc 1354659958371568,
    Int.ofNat 2210146734266598, Int.negSucc 1863647972708451, Int.ofNat 1072905483320043, Int.negSucc 440317938533189, Int.ofNat 125495861965806, Int.negSucc 20236913173140, Int.negSucc 2719646180206, Int.ofNat 3468650483658,
    Int.negSucc 504531250019, Int.negSucc 845686608953, Int.ofNat 567070346528, Int.negSucc 219670579801, Int.ofNat 22198762224, Int.ofNat 258845431901, Int.negSucc 284232905951, Int.negSucc 8824265112,
    Int.ofNat 194628814371, Int.negSucc 54736221647, Int.negSucc 101666181549, Int.ofNat 62767521488, Int.ofNat 26464115563, Int.negSucc 62684308963, Int.ofNat 24514777607, Int.ofNat 22736230721,
    Int.negSucc 24289643315, Int.ofNat 26144190962, Int.ofNat 2390354306, Int.negSucc 45994776647, Int.ofNat 8473081789, Int.ofNat 38386449966, Int.negSucc 6693323829, Int.negSucc 22408974392,
    Int.ofNat 2181825503, Int.ofNat 10052461144, Int.ofNat 170022692, Int.negSucc 3507676449, Int.negSucc 544975370, Int.ofNat 904382859, Int.ofNat 272955595, Int.negSucc 142987216,
    Int.negSucc 62305390, Int.negSucc 2520791, Int.ofNat 3395012, Int.ofNat 9319707, Int.negSucc 747924, Int.negSucc 1802562, Int.ofNat 1141447, Int.negSucc 498330,
    Int.negSucc 66756, Int.ofNat 153064, Int.negSucc 88716, Int.ofNat 33473, Int.negSucc 3082, Int.negSucc 4020, Int.ofNat 3500, Int.negSucc 1783,
    Int.ofNat 697, Int.negSucc 225, Int.ofNat 62, Int.negSucc 14, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 801533376353347, Int.negSucc 2228203030535076, Int.ofNat 3251967053147515, Int.negSucc 3070613160225787, Int.ofNat 1104241603995850, Int.ofNat 1561432821026742, Int.negSucc 3256445169094229, Int.ofNat 3230997338415781,
    Int.negSucc 2052376080468952, Int.ofNat 787107912813227, Int.negSucc 62523069666178, Int.negSucc 140863152523887, Int.ofNat 112617758974664, Int.negSucc 55153634027464, Int.ofNat 21487601057968, Int.negSucc 5323243557813,
    Int.negSucc 665228607080, Int.ofNat 785156335199, Int.ofNat 283798672092, Int.negSucc 478816281216, Int.ofNat 265673111564, Int.negSucc 48489183005, Int.negSucc 152137804279, Int.ofNat 190720958397,
    Int.negSucc 3358183629, Int.negSucc 107578545058, Int.ofNat 14128949328, Int.ofNat 63438572683, Int.negSucc 37339255937, Int.negSucc 36615656237, Int.ofNat 51268929730, Int.negSucc 1638998822,
    Int.negSucc 14653364059, Int.ofNat 26942496839, Int.negSucc 26850740056, Int.negSucc 30434293839, Int.ofNat 37351319815, Int.ofNat 22538094100, Int.negSucc 26012966172, Int.negSucc 13206204439,
    Int.ofNat 12198623056, Int.ofNat 6369106535, Int.negSucc 4016728299, Int.negSucc 2429510800, Int.ofNat 827054606, Int.ofNat 640431401, Int.negSucc 15262658, Int.negSucc 72941368,
    Int.negSucc 75364759, Int.negSucc 8170699, Int.ofNat 38646463, Int.negSucc 5733000, Int.negSucc 7358400, Int.ofNat 6107534, Int.negSucc 2012160, Int.negSucc 587289,
    Int.ofNat 885874, Int.negSucc 473004, Int.ofNat 132128, Int.ofNat 14324, Int.negSucc 36916, Int.ofNat 24326, Int.negSucc 11106, Int.ofNat 4045,
    Int.negSucc 1235, Int.ofNat 322, Int.negSucc 73, Int.ofNat 14, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 375980354244246, Int.negSucc 672274580473556, Int.ofNat 887791889573255, Int.negSucc 2004780996297959, Int.ofNat 3608704444538395, Int.negSucc 4398057999169584, Int.ofNat 3543254970697576, Int.negSucc 1566621889870264,
    Int.negSucc 247826037795223, Int.ofNat 1065052488640904, Int.negSucc 982263616670510, Int.ofNat 566493231314456, Int.negSucc 234184261163063, Int.ofNat 74791951444552, Int.negSucc 19217180297779, Int.ofNat 3006164930510,
    Int.ofNat 169478652781, Int.ofNat 247230744523, Int.negSucc 392869409701, Int.ofNat 9946731500, Int.ofNat 253794926508, Int.negSucc 259946982481, Int.ofNat 103389563796, Int.ofNat 121005947609,
    Int.negSucc 157915305390, Int.negSucc 9116557666, Int.ofNat 80540721675, Int.negSucc 3509826248, Int.negSucc 72243998760, Int.ofNat 26910589262, Int.ofNat 59327595056, Int.negSucc 39854401762,
    Int.negSucc 6674320606, Int.ofNat 23068148898, Int.negSucc 35267518885, Int.negSucc 3862499590, Int.ofNat 41528819470, Int.negSucc 2237036748, Int.negSucc 27763516449, Int.ofNat 790718529,
    Int.ofNat 13121949173, Int.ofNat 937361682, Int.negSucc 4509241779, Int.negSucc 1151357141, Int.ofNat 1021511772, Int.ofNat 700670186, Int.negSucc 106894326, Int.negSucc 304203741,
    Int.ofNat 18676972, Int.ofNat 92764663, Int.negSucc 33337061, Int.negSucc 7749847, Int.ofNat 15670195, Int.negSucc 7663974, Int.negSucc 5118, Int.ofNat 2014743,
    Int.negSucc 1375469, Int.ofNat 463655, Int.negSucc 7697, Int.negSucc 88279, Int.ofNat 63821, Int.negSucc 29273, Int.ofNat 10239, Int.negSucc 2861,
    Int.ofNat 637, Int.negSucc 106, Int.ofNat 9, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 700597892138341, Int.ofNat 1926891026812396, Int.negSucc 3175023637666064, Int.ofNat 4270957464882315, Int.negSucc 4246122240260838, Int.ofNat 2761042579484364, Int.negSucc 482699890559183, Int.negSucc 1398962023332046,
    Int.ofNat 2114314823456980, Int.negSucc 1780542291299341, Int.ofNat 1043880594288315, Int.negSucc 443070589309529, Int.ofNat 133053630195617, Int.negSucc 24033332153506, Int.negSucc 763268732843, Int.ofNat 1981383314400,
    Int.negSucc 32152679879, Int.negSucc 262214851426, Int.negSucc 307645420011, Int.ofNat 385646938475, Int.negSucc 21667531605, Int.negSucc 230272343697, Int.ofNat 262489753747, Int.negSucc 108250930562,
    Int.negSucc 113283516234, Int.ofNat 142101956064, Int.negSucc 3606701682, Int.negSucc 84656615151, Int.ofNat 7967858165, Int.ofNat 81093275492, Int.negSucc 18988642785, Int.negSucc 55835188654,
    Int.ofNat 44472015425, Int.ofNat 3525300668, Int.negSucc 51952874907, Int.ofNat 26880315956, Int.ofNat 40939832541, Int.negSucc 26151685265, Int.negSucc 25282112032, Int.ofNat 14074163267,
    Int.ofNat 13064878161, Int.negSucc 4907540254, Int.negSucc 5743026212, Int.ofNat 1037856683, Int.ofNat 2142845978, Int.negSucc 125042385, Int.negSucc 670235139, Int.ofNat 77996276,
    Int.ofNat 150768474, Int.negSucc 74711327, Int.ofNat 122067, Int.ofNat 26348479, Int.negSucc 16012259, Int.ofNat 1308795, Int.ofNat 3488545, Int.negSucc 2583159,
    Int.ofNat 818083, Int.ofNat 49868, Int.negSucc 194398, Int.ofNat 118177, Int.negSucc 43281, Int.ofNat 9426, Int.ofNat 33, Int.negSucc 1123,
    Int.ofNat 622, Int.negSucc 229, Int.ofNat 66, Int.negSucc 16, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 202663233925766, Int.negSucc 1065870184894808, Int.ofNat 2296994900141588, Int.negSucc 2629867641069192, Int.ofNat 1378022655992393, Int.ofNat 721800013691473, Int.negSucc 2290646703582233, Int.ofNat 2555434713400756,
    Int.negSucc 1804071252520724, Int.ofNat 834657979346965, Int.negSucc 198772649417100, Int.negSucc 40399775955489, Int.ofNat 68098266551276, Int.negSucc 41681278115268, Int.ofNat 18136323683047, Int.negSucc 4718129120924,
    Int.negSucc 268658700626, Int.ofNat 437827052729, Int.ofNat 112808461268, Int.ofNat 100303315599, Int.negSucc 360792279694, Int.ofNat 207117361882, Int.ofNat 133768470029, Int.negSucc 323828918498,
    Int.ofNat 186602814859, Int.ofNat 78031872418, Int.negSucc 181134594329, Int.ofNat 41209319078, Int.ofNat 94900985247, Int.negSucc 24352893235, Int.negSucc 62938410841, Int.ofNat 33955614927,
    Int.ofNat 39721373544, Int.negSucc 67627874953, Int.negSucc 13251858652, Int.ofNat 74655514524, Int.negSucc 531719760, Int.negSucc 54368658244, Int.ofNat 2087442063, Int.ofNat 29421676684,
    Int.negSucc 367587743, Int.negSucc 12561602394, Int.negSucc 297550632, Int.ofNat 4356973568, Int.ofNat 55506440, Int.negSucc 1223255434, Int.ofNat 178260304, Int.ofNat 229914716,
    Int.negSucc 157654981, Int.ofNat 19210328, Int.ofNat 51604459, Int.negSucc 34711617, Int.ofNat 2047510, Int.ofNat 8713758, Int.negSucc 5684247, Int.ofNat 1179042,
    Int.ofNat 623452, Int.negSucc 641512, Int.ofNat 281501, Int.negSucc 56296, Int.negSucc 15178, Int.ofNat 19871, Int.negSucc 10815, Int.ofNat 4257,
    Int.negSucc 1351, Int.ofNat 360, Int.negSucc 82, Int.ofNat 16, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 286357192489494, Int.negSucc 306054838482667, Int.ofNat 102048249991, Int.negSucc 447143644207291, Int.ofNat 1599282042472457, Int.negSucc 2492157956258237, Int.ofNat 2299939761725495, Int.negSucc 1178771513592001,
    Int.negSucc 19351947580580, Int.ofNat 633832466714287, Int.negSucc 640634399556007, Int.ofNat 390619058651524, Int.negSucc 172036956990422, Int.ofNat 60043146657067, Int.negSucc 16982234411663, Int.ofNat 2664940191610,
    Int.ofNat 613502489505, Int.negSucc 284146860825, Int.negSucc 85664734021, Int.ofNat 69341697324, Int.negSucc 147530970630, Int.ofNat 304177678565, Int.negSucc 291010668932, Int.ofNat 8964994881,
    Int.ofNat 267143506910, Int.negSucc 280454523149, Int.ofNat 23808179494, Int.ofNat 187911947195, Int.negSucc 99590978076, Int.negSucc 50278746482, Int.ofNat 58884300916, Int.ofNat 16382843133,
    Int.negSucc 57589507885, Int.negSucc 24327703288, Int.ofNat 72962863058, Int.ofNat 24658418289, Int.negSucc 63974566151, Int.negSucc 16339808022, Int.ofNat 38986802014, Int.ofNat 7908634619,
    Int.negSucc 17554326919, Int.negSucc 2577218642, Int.ofNat 6001681814, Int.ofNat 144861026, Int.negSucc 1477284344, Int.ofNat 467250234, Int.ofNat 123935930, Int.negSucc 315334310,
    Int.ofNat 133789704, Int.ofNat 78608202, Int.negSucc 86521779, Int.ofNat 15501192, Int.ofNat 18001211, Int.negSucc 14326681, Int.ofNat 3409354, Int.ofNat 1503637,
    Int.negSucc 1704988, Int.ofNat 757392, Int.negSucc 138985, Int.negSucc 55248, Int.ofNat 62023, Int.negSucc 32380, Int.ofNat 12223, Int.negSucc 3657,
    Int.ofNat 891, Int.negSucc 176, Int.ofNat 26, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 271643855618091, Int.ofNat 786687073723443, Int.negSucc 1419504473374112, Int.ofNat 2090746792820129, Int.negSucc 2253226248388400, Int.ofNat 1564335912707909, Int.negSucc 279063999686656, Int.negSucc 896237934908126,
    Int.ofNat 1400394069568743, Int.negSucc 1221451969341599, Int.ofNat 743931248959779, Int.negSucc 331920442755169, Int.ofNat 108736432545402, Int.negSucc 24761603616648, Int.ofNat 2539815117456, Int.ofNat 620401539720,
    Int.ofNat 149240013092, Int.negSucc 537072995539, Int.ofNat 317559435107, Int.negSucc 171077917264, Int.ofNat 114922298297, Int.ofNat 35622504723, Int.negSucc 282747083004, Int.ofNat 358480565347,
    Int.negSucc 161362445054, Int.negSucc 161655229668, Int.ofNat 323058238986, Int.negSucc 127322984050, Int.negSucc 122914971514, Int.ofNat 150725806736, Int.negSucc 25222680368, Int.negSucc 78797784042,
    Int.ofNat 23837891363, Int.ofNat 46370419918, Int.ofNat 13054659090, Int.negSucc 37268237455, Int.negSucc 23261204104, Int.ofNat 24913523994, Int.ofNat 14640976166, Int.negSucc 11476778002,
    Int.negSucc 5002982129, Int.ofNat 3245124197, Int.ofNat 306807834, Int.negSucc 97656177, Int.ofNat 715004087, Int.negSucc 556257009, Int.negSucc 401627899, Int.ofNat 419165261,
    Int.ofNat 45568657, Int.negSucc 168478605, Int.ofNat 54861240, Int.ofNat 24710889, Int.negSucc 27755180, Int.ofNat 8285025, Int.ofNat 2098606, Int.negSucc 3116845,
    Int.ofNat 1440150, Int.negSucc 253437, Int.negSucc 116453, Int.ofNat 118532, Int.negSucc 55925, Int.ofNat 17616, Int.negSucc 3563, Int.ofNat 159,
    Int.ofNat 228, Int.negSucc 122, Int.ofNat 41, Int.negSucc 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 39076373157042, Int.negSucc 350616385717843, Int.ofNat 1184176707060893, Int.negSucc 1516201685083345, Int.ofNat 873150391016527, Int.ofNat 363929287938013, Int.negSucc 1369981083119397, Int.ofNat 1619972420662776,
    Int.negSucc 1219277873906297, Int.ofNat 627257297167963, Int.negSucc 201649237048025, Int.ofNat 15467132499492, Int.ofNat 26540785811100, Int.negSucc 21064013788078, Int.ofNat 9902068569010, Int.negSucc 2425941406681,
    Int.negSucc 445796575578, Int.ofNat 339753362590, Int.ofNat 260000532799, Int.negSucc 376534202164, Int.ofNat 266089584340, Int.negSucc 220778731494, Int.ofNat 111869586416, Int.ofNat 133014656265,
    Int.negSucc 334609157364, Int.ofNat 304781200819, Int.ofNat 11142604521, Int.negSucc 279259134630, Int.ofNat 226773999752, Int.ofNat 14811194117, Int.negSucc 175307984363, Int.ofNat 91893111675,
    Int.ofNat 54599637311, Int.negSucc 52535119019, Int.ofNat 5047575745, Int.ofNat 4726084974, Int.negSucc 16325858482, Int.ofNat 8193916183, Int.ofNat 12867401581, Int.negSucc 4197473614,
    Int.negSucc 8073609264, Int.ofNat 67116279, Int.ofNat 4509515740, Int.ofNat 833940481, Int.negSucc 2268784829, Int.negSucc 339491924, Int.ofNat 979472571, Int.negSucc 71094374,
    Int.negSucc 305041083, Int.ofNat 126222958, Int.ofNat 37214149, Int.negSucc 50412764, Int.ofNat 14392425, Int.ofNat 4724269, Int.negSucc 5779232, Int.ofNat 2203126,
    Int.negSucc 61330, Int.negSucc 399551, Int.ofNat 248997, Int.negSucc 78841, Int.ofNat 6158, Int.ofNat 8691, Int.negSucc 6315, Int.ofNat 2750,
    Int.negSucc 918, Int.ofNat 252, Int.negSucc 59, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p4 : List (List Int) := [
  [
    Int.ofNat 210737010245826, Int.negSucc 204818243137408, Int.negSucc 113087442906402, Int.negSucc 26669348086185, Int.ofNat 671972785475051, Int.negSucc 1264601026747172, Int.ofNat 1266283508686001, Int.negSucc 703005302354082,
    Int.ofNat 42137603406248, Int.ofNat 320711913773881, Int.negSucc 345272332221913, Int.ofNat 217106575143707, Int.negSucc 98676444756919, Int.ofNat 36070426974224, Int.negSucc 10976029378189, Int.ofNat 2154942743919,
    Int.negSucc 61381222431, Int.ofNat 246929338075, Int.negSucc 404767789618, Int.ofNat 140726641144, Int.ofNat 128576656343, Int.negSucc 257334627469, Int.ofNat 296357491058, Int.negSucc 227141763428,
    Int.ofNat 36991131324, Int.ofNat 234977325949, Int.negSucc 339976292059, Int.ofNat 145522746403, Int.ofNat 157057460336, Int.negSucc 277942939198, Int.ofNat 91374593212, Int.ofNat 133321152522,
    Int.negSucc 137320800323, Int.ofNat 18903799722, Int.ofNat 75385777201, Int.negSucc 69935000219, Int.negSucc 24700357904, Int.ofNat 57681583098, Int.ofNat 6286463197, Int.negSucc 32726979636,
    Int.negSucc 2203329875, Int.ofNat 15154391060, Int.ofNat 833888351, Int.negSucc 6130458694, Int.ofNat 103208972, Int.ofNat 2150725346, Int.negSucc 425900245, Int.negSucc 563102270,
    Int.ofNat 297136131, Int.ofNat 52661830, Int.negSucc 100871458, Int.ofNat 30594751, Int.ofNat 10170145, Int.negSucc 12392281, Int.ofNat 4326618, Int.ofNat 332717,
    Int.negSucc 1119116, Int.ofNat 601619, Int.negSucc 150430, Int.negSucc 17263, Int.ofNat 37396, Int.negSucc 21499, Int.ofNat 8463, Int.negSucc 2603,
    Int.ofNat 652, Int.negSucc 134, Int.ofNat 22, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 108401759411326, Int.ofNat 326043760032735, Int.negSucc 621145400520647, Int.ofNat 951633092114174, Int.negSucc 1042698147664298, Int.ofNat 699923428046685, Int.negSucc 40708661402739, Int.negSucc 564045438587758,
    Int.ofNat 811175621816802, Int.negSucc 693095395197331, Int.ofNat 419230280274796, Int.negSucc 187445073944139, Int.ofNat 62695096580349, Int.negSucc 15469116597051, Int.ofNat 2324719197555, Int.ofNat 85040293867,
    Int.negSucc 21084901330, Int.negSucc 45887331311, Int.negSucc 199262817566, Int.ofNat 333412831194, Int.negSucc 261384444481, Int.ofNat 98804162307, Int.ofNat 88822497796, Int.negSucc 224344287321,
    Int.ofNat 296142823485, Int.negSucc 182276836231, Int.negSucc 81993005435, Int.ofNat 284411491660, Int.negSucc 262644894301, Int.negSucc 23826252678, Int.ofNat 246507109634, Int.negSucc 163569618363,
    Int.negSucc 34853755414, Int.ofNat 157411964767, Int.negSucc 99119509167, Int.negSucc 83213939547, Int.ofNat 110034078881, Int.ofNat 30434240197, Int.negSucc 70169967317, Int.negSucc 7798930230,
    Int.ofNat 33459815798, Int.ofNat 390463403, Int.negSucc 12980278421, Int.ofNat 1406947408, Int.ofNat 4108618833, Int.negSucc 1253184417, Int.negSucc 913578543, Int.ofNat 626040171,
    Int.ofNat 37571602, Int.negSucc 178585199, Int.ofNat 65020662, Int.ofNat 13745316, Int.negSucc 22019511, Int.ofNat 8244558, Int.ofNat 441923, Int.negSucc 2012708,
    Int.ofNat 1071762, Int.negSucc 241442, Int.negSucc 51473, Int.ofNat 72733, Int.negSucc 36483, Int.ofNat 11916, Int.negSucc 2560, Int.ofNat 201,
    Int.ofNat 114, Int.negSucc 69, Int.ofNat 23, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 71120876723804, Int.negSucc 98003896953180, Int.ofNat 562363309645450, Int.negSucc 741481540758648, Int.ofNat 378496313426114, Int.ofNat 299987667618265, Int.negSucc 829043512361132, Int.ofNat 927923918712458,
    Int.negSucc 673724211575216, Int.ofNat 331608446004366, Int.negSucc 96742282497215, Int.ofNat 54771980245, Int.ofNat 18014835580516, Int.negSucc 12708672870212, Int.ofNat 5970608645684, Int.negSucc 1801661402407,
    Int.ofNat 126635463089, Int.negSucc 30542318114, Int.ofNat 174609292921, Int.negSucc 22417457126, Int.negSucc 186793524841, Int.ofNat 291519032477, Int.negSucc 211329214537, Int.ofNat 83381046291,
    Int.ofNat 86051057244, Int.negSucc 251261000546, Int.ofNat 242485515291, Int.negSucc 91089626919, Int.negSucc 173324039633, Int.ofNat 293926315816, Int.negSucc 89174549287, Int.negSucc 141023823364,
    Int.ofNat 200320244345, Int.negSucc 70903377003, Int.negSucc 151448164240, Int.ofNat 144341097867, Int.ofNat 70058676569, Int.negSucc 111809911001, Int.negSucc 19978021203, Int.ofNat 58579819245,
    Int.ofNat 671712444, Int.negSucc 23363947624, Int.ofNat 3453041107, Int.ofNat 7160772262, Int.negSucc 2617104460, Int.negSucc 1446162890, Int.ofNat 1150016632, Int.ofNat 15129753,
    Int.negSucc 299656863, Int.ofNat 112368270, Int.ofNat 23567465, Int.negSucc 36204519, Int.ofNat 11808181, Int.ofNat 2052010, Int.negSucc 3526767, Int.ofNat 1430792,
    Int.negSucc 73914, Int.negSucc 232666, Int.ofNat 145698, Int.negSucc 43621, Int.ofNat 1340, Int.ofNat 6229, Int.negSucc 4102, Int.ofNat 1718,
    Int.negSucc 559, Int.ofNat 150, Int.negSucc 34, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 118036107939576, Int.negSucc 114321694320710, Int.negSucc 66219707431367, Int.negSucc 4136575205601, Int.ofNat 349317151291606, Int.negSucc 659725802561519, Int.ofNat 643864911454829, Int.negSucc 326249044206287,
    Int.negSucc 30544258875819, Int.ofNat 213334616430020, Int.negSucc 209552974704973, Int.ofNat 127436399692012, Int.negSucc 56844511797295, Int.ofNat 20527547629875, Int.negSucc 6202899468507, Int.ofNat 1130932157674,
    Int.ofNat 203899034413, Int.negSucc 182830781407, Int.ofNat 128704463012, Int.negSucc 153695525086, Int.ofNat 151832287621, Int.ofNat 310983061, Int.negSucc 163094927409, Int.ofNat 213426532192,
    Int.negSucc 205484713792, Int.ofNat 43749009129, Int.ofNat 122831091871, Int.negSucc 226022422769, Int.ofNat 204817976715, Int.ofNat 50799347524, Int.negSucc 226464683773, Int.ofNat 162292889876,
    Int.ofNat 11894367180, Int.negSucc 195242603912, Int.ofNat 137721915033, Int.ofNat 116142430548, Int.negSucc 143641570057, Int.negSucc 39609133736, Int.ofNat 86986500788, Int.ofNat 2792821000,
    Int.negSucc 37419170679, Int.ofNat 6204025499, Int.ofNat 11712590994, Int.negSucc 4781418068, Int.negSucc 2276032172, Int.ofNat 2038091055, Int.negSucc 31176052, Int.negSucc 520671563,
    Int.ofNat 201044696, Int.ofNat 46051980, Int.negSucc 66723521, Int.ofNat 18874339, Int.ofNat 6461777, Int.negSucc 7385174, Int.ofNat 2331754, Int.ofNat 368998,
    Int.negSucc 708931, Int.ofNat 340782, Int.negSucc 66939, Int.negSucc 22361, Int.ofNat 26415, Int.negSucc 13699, Int.ofNat 5087, Int.negSucc 1493,
    Int.ofNat 356, Int.negSucc 69, Int.ofNat 10, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 29970945267210, Int.ofNat 125600547391523, Int.negSucc 292852695691943, Int.ofNat 459573783406504, Int.negSucc 476077399555864, Int.ofNat 261057575211016, Int.ofNat 96144411032163, Int.negSucc 392123685530604,
    Int.ofNat 482705876645798, Int.negSucc 386013191132189, Int.ofNat 223216341651293, Int.negSucc 95873915489273, Int.ofNat 30652176034135, Int.negSucc 6980081109794, Int.ofNat 706169282579, Int.ofNat 355209973970,
    Int.negSucc 147900586583, Int.negSucc 4825444359, Int.ofNat 38460457997, Int.negSucc 77609379841, Int.ofNat 141392142221, Int.negSucc 198225370940, Int.ofNat 102684405294, Int.negSucc 2542998391,
    Int.negSucc 130671299829, Int.ofNat 204513866296, Int.negSucc 130856814902, Int.ofNat 27799192718, Int.ofNat 156558522530, Int.negSucc 222591816650, Int.ofNat 54986498495, Int.ofNat 108346610105,
    Int.negSucc 185758786827, Int.ofNat 82652732247, Int.ofNat 151984608615, Int.negSucc 148618537661, Int.negSucc 64618993100, Int.ofNat 110139064243, Int.ofNat 8350988161, Int.negSucc 52975916543,
    Int.ofNat 8823738170, Int.ofNat 17503109330, Int.negSucc 7614040424, Int.negSucc 3367075754, Int.ofNat 3298965950, Int.negSucc 137474905, Int.negSucc 833704042, Int.ofNat 344226416,
    Int.ofNat 70217014, Int.negSucc 111431783, Int.ofNat 31720185, Int.ofNat 11398637, Int.negSucc 12627781, Int.ofNat 3715371, Int.ofNat 857124, Int.negSucc 1273726,
    Int.ofNat 548387, Int.negSucc 70358, Int.negSucc 60073, Int.ofNat 49176, Int.negSucc 20876, Int.ofNat 5823, Int.negSucc 899, Int.negSucc 94,
    Int.ofNat 125, Int.negSucc 53, Int.ofNat 16, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 57072061665688, Int.negSucc 18906530741608, Int.ofNat 267964769495761, Int.negSucc 342487086608629, Int.ofNat 114047491943820, Int.ofNat 263429091141658, Int.negSucc 520741465723948, Int.ofNat 522137413873148,
    Int.negSucc 341734967257998, Int.ofNat 141518414992791, Int.negSucc 21645446276143, Int.negSucc 16698291698839, Int.ofNat 16317258216956, Int.negSucc 8701608006975, Int.ofNat 3550601953970, Int.negSucc 881791633025,
    Int.negSucc 134656592760, Int.ofNat 201625788435, Int.negSucc 97861562643, Int.ofNat 32927267167, Int.negSucc 40971958620, Int.negSucc 53111136821, Int.ofNat 136370413165, Int.negSucc 144269641291,
    Int.ofNat 115389326013, Int.ofNat 27655621913, Int.negSucc 114026646554, Int.ofNat 152499452202, Int.negSucc 121610082197, Int.negSucc 59663003946, Int.ofNat 158661938935, Int.negSucc 120052621826,
    Int.ofNat 1908573175, Int.ofNat 159914805003, Int.negSucc 120369162119, Int.negSucc 89041140345, Int.ofNat 119770314526, Int.ofNat 18567200345, Int.negSucc 67206557246, Int.ofNat 9720202495,
    Int.ofNat 24410219505, Int.negSucc 10597443381, Int.negSucc 4993321892, Int.ofNat 4913291028, Int.negSucc 177569339, Int.negSucc 1296010162, Int.ofNat 516795677, Int.ofNat 129397171,
    Int.negSucc 175179051, Int.ofNat 40188919, Int.ofNat 23593452, Int.negSucc 19326538, Int.ofNat 3412984, Int.ofNat 2720712, Int.negSucc 2132557, Int.ofNat 537250,
    Int.ofNat 154895, Int.negSucc 199632, Int.ofNat 88895, Int.negSucc 17436, Int.negSucc 4639, Int.ofNat 5811, Int.negSucc 3031, Int.ofNat 1142,
    Int.negSucc 346, Int.ofNat 88, Int.negSucc 19, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 55381895999384, Int.negSucc 53707110816524, Int.negSucc 22319178404102, Int.negSucc 35950518490213, Int.ofNat 224246239775861, Int.negSucc 368072951088618, Int.ofNat 322075982268587, Int.negSucc 121930061429661,
    Int.negSucc 76231774662421, Int.ofNat 160917344553315, Int.negSucc 138892323294469, Int.ofNat 79454733722668, Int.negSucc 33682935840293, Int.ofNat 11453362217908, Int.negSucc 3237827732016, Int.ofNat 526829991211,
    Int.ofNat 71419235192, Int.negSucc 23657437039, Int.negSucc 99552096513, Int.ofNat 104201024047, Int.negSucc 87365010406, Int.ofNat 96013752356, Int.negSucc 26566230677, Int.negSucc 24793349869,
    Int.ofNat 110016761857, Int.negSucc 132275391259, Int.ofNat 58848750819, Int.ofNat 6600858146, Int.negSucc 115960928142, Int.ofNat 135129157894, Int.negSucc 26821482504, Int.negSucc 67070090174,
    Int.ofNat 130597855814, Int.negSucc 65959350250, Int.negSucc 102644092094, Int.ofNat 109679776997, Int.ofNat 31520465767, Int.negSucc 75787068606, Int.ofNat 7974481612, Int.ofNat 31351957821,
    Int.negSucc 13222867442, Int.negSucc 7107261385, Int.ofNat 6867863233, Int.negSucc 153596758, Int.negSucc 1969364655, Int.ofNat 761389667, Int.ofNat 238632644, Int.negSucc 286058750,
    Int.ofNat 52150581, Int.ofNat 49438524, Int.negSucc 33503156, Int.ofNat 2699659, Int.ofNat 6976260, Int.negSucc 4202724, Int.ofNat 593928, Int.ofNat 643022,
    Int.negSucc 517736, Int.ofNat 183704, Int.negSucc 13048, Int.negSucc 25927, Int.ofNat 19286, Int.negSucc 8610, Int.ofNat 2891, Int.negSucc 773,
    Int.ofNat 165, Int.negSucc 27, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1922285112994, Int.ofNat 43237134217697, Int.negSucc 153811755494657, Int.ofNat 246010488885551, Int.negSucc 230642421995279, Int.ofNat 83006204873254, Int.ofNat 122793564243495, Int.negSucc 269054768408628,
    Int.ofNat 291066335570713, Int.negSucc 216333874410553, Int.ofNat 117859774412270, Int.negSucc 47565292850645, Int.ofNat 13948401781190, Int.negSucc 2727552148987, Int.ofNat 110947413537, Int.ofNat 120004763409,
    Int.ofNat 49049210284, Int.negSucc 107514012060, Int.ofNat 71149393605, Int.ofNat 2835031767, Int.negSucc 13578195757, Int.ofNat 62804991318, Int.negSucc 84313401721, Int.ofNat 76518105712,
    Int.negSucc 52104501137, Int.negSucc 39705196647, Int.ofNat 79407104106, Int.negSucc 91434580946, Int.ofNat 59727386013, Int.ofNat 46994020525, Int.negSucc 92643579088, Int.ofNat 74220542020,
    Int.negSucc 6335867076, Int.negSucc 98510781646, Int.ofNat 80862922352, Int.ofNat 44020295888, Int.negSucc 75044615279, Int.ofNat 2637110816, Int.ofNat 36741863188, Int.negSucc 14279777019,
    Int.negSucc 9588089366, Int.ofNat 8698358611, Int.ofNat 62798862, Int.negSucc 2762624340, Int.ofNat 1013576650, Int.ofNat 391589425, Int.negSucc 423045006, Int.ofNat 62825662,
    Int.ofNat 83323909, Int.negSucc 50708342, Int.ofNat 1195071, Int.ofNat 12246906, Int.negSucc 6429878, Int.ofNat 426923, Int.ofNat 1277376, Int.negSucc 838131,
    Int.ofNat 229600, Int.ofNat 26692, Int.negSucc 58761, Int.ofNat 31792, Int.negSucc 10509, Int.ofNat 1989, Int.ofNat 96, Int.negSucc 258,
    Int.ofNat 126, Int.negSucc 43, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc2_p5 : List (List Int) := [
  [
    Int.negSucc 36558299153518, Int.negSucc 406135020480, Int.ofNat 132529413538264, Int.negSucc 157159813651647, Int.ofNat 12538300873144, Int.ofNat 197454463658523, Int.negSucc 316978277040946, Int.ofNat 284503019684993,
    Int.negSucc 161676918748983, Int.ofNat 46895741841432, Int.ofNat 10474700272058, Int.negSucc 20659123930815, Int.ofNat 13251072768323, Int.negSucc 5948873884707, Int.ofNat 2182526881198, Int.negSucc 535743205305,
    Int.ofNat 4816152994, Int.ofNat 26881599378, Int.ofNat 71828078901, Int.negSucc 77817892505, Int.ofNat 50670121331, Int.negSucc 36276863984, Int.negSucc 5813710189, Int.ofNat 26264002927,
    Int.negSucc 69746976819, Int.ofNat 71060735842, Int.negSucc 24720411817, Int.negSucc 14399997697, Int.ofNat 71747279699, Int.negSucc 71002759570, Int.ofNat 13245496381, Int.ofNat 35369108842,
    Int.negSucc 75020442019, Int.ofNat 42290977622, Int.ofNat 50563216532, Int.negSucc 64092517269, Int.negSucc 5041488356, Int.ofNat 39120280079, Int.negSucc 13227020061, Int.negSucc 12250709726,
    Int.ofNat 10104360415, Int.ofNat 646503230, Int.negSucc 3702386880, Int.ofNat 1197290886, Int.ofNat 661507856, Int.negSucc 593080364, Int.ofNat 41578977, Int.ofNat 144544274,
    Int.negSucc 68662411, Int.negSucc 9657697, Int.ofNat 22422548, Int.negSucc 8136428, Int.negSucc 1613302, Int.ofNat 2873242, Int.negSucc 1213573, Int.ofNat 44413,
    Int.ofNat 236903, Int.negSucc 152813, Int.ofNat 48344, Int.negSucc 2262, Int.negSucc 6976, Int.ofNat 4915, Int.negSucc 2170, Int.ofNat 742,
    Int.negSucc 209, Int.ofNat 50, Int.negSucc 10, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 20949531828089, Int.negSucc 19925475959375, Int.negSucc 953341783940, Int.negSucc 46968167910527, Int.ofNat 147452596848038, Int.negSucc 204586332559356, Int.ofNat 152262212251041, Int.negSucc 26229827224093,
    Int.negSucc 81719061538033, Int.ofNat 116165413049203, Int.negSucc 90620703157091, Int.ofNat 49008517054821, Int.negSucc 19778972794575, Int.ofNat 6389003385897, Int.negSucc 1735164500838, Int.ofNat 346707364017,
    Int.negSucc 22453324001, Int.ofNat 23019557378, Int.negSucc 40062249926, Int.negSucc 1766452494, Int.ofNat 22638777615, Int.negSucc 48604316045, Int.ofNat 45019784354, Int.negSucc 34550366108,
    Int.ofNat 18354576000, Int.ofNat 27879082489, Int.negSucc 45294588417, Int.ofNat 49847779566, Int.negSucc 26512935092, Int.negSucc 27385678133, Int.ofNat 47539272074, Int.negSucc 40646999271,
    Int.ofNat 6347321156, Int.ofNat 47927999107, Int.negSucc 44901424059, Int.negSucc 12853438130, Int.ofNat 36941039706, Int.negSucc 9855966362, Int.negSucc 14272982710, Int.ofNat 10549496565,
    Int.ofNat 1486981711, Int.negSucc 4584310515, Int.ofNat 1296134320, Int.ofNat 1007077841, Int.negSucc 797316501, Int.ofNat 2677667, Int.ofNat 235440786, Int.negSucc 96302060,
    Int.negSucc 27110640, Int.ofNat 39885891, Int.negSucc 11629500, Int.negSucc 5005602, Int.ofNat 5802102, Int.negSucc 1996786, Int.negSucc 249367, Int.ofNat 615840,
    Int.negSucc 327162, Int.ofNat 79335, Int.ofNat 12644, Int.negSucc 22686, Int.ofNat 12819, Int.negSucc 4971, Int.ofNat 1482, Int.negSucc 345,
    Int.ofNat 59, Int.negSucc 5, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10821560796826, Int.ofNat 12099204375453, Int.negSucc 86419347873024, Int.ofNat 138390769642008, Int.negSucc 114356736069533, Int.ofNat 14449833316978, Int.ofNat 104249531398676, Int.negSucc 174032472617990,
    Int.ofNat 169535749458550, Int.negSucc 116814716720458, Int.ofNat 59171658630102, Int.negSucc 21782381216592, Int.ofNat 5437331193133, Int.negSucc 601155538616, Int.negSucc 234764753278, Int.ofNat 152190963894,
    Int.negSucc 26562910552, Int.negSucc 4200147756, Int.negSucc 33906664144, Int.ofNat 39738488854, Int.negSucc 27808496644, Int.ofNat 12753048055, Int.ofNat 10749293624, Int.negSucc 19378342596,
    Int.ofNat 37308587586, Int.negSucc 33303127551, Int.ofNat 11118742693, Int.ofNat 10408555182, Int.negSucc 37604905079, Int.ofNat 34212478806, Int.negSucc 8066138417, Int.negSucc 15873100807,
    Int.ofNat 36267131355, Int.negSucc 23273451158, Int.negSucc 17935549862, Int.ofNat 30456898717, Int.negSucc 4865174718, Int.negSucc 15156076292, Int.ofNat 9669545949, Int.ofNat 2615582032,
    Int.negSucc 5174266326, Int.ofNat 1136774870, Int.ofNat 1411186854, Int.negSucc 948975058, Int.negSucc 89703084, Int.ofNat 338676207, Int.negSucc 111474441, Int.negSucc 55530374,
    Int.ofNat 58718619, Int.negSucc 12144130, Int.negSucc 10404990, Int.ofNat 8846041, Int.negSucc 2193690, Int.negSucc 938744, Int.ofNat 1067651, Int.negSucc 431396,
    Int.ofNat 39494, Int.ofNat 60029, Int.negSucc 44315, Int.ofNat 17354, Int.negSucc 3876, Int.negSucc 54, Int.ofNat 510, Int.negSucc 284,
    Int.ofNat 106, Int.negSucc 31, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 19845338858253, Int.ofNat 713004803136, Int.ofNat 66082479152982, Int.negSucc 69225499091355, Int.negSucc 18336061504684, Int.ofNat 130365082168163, Int.negSucc 180214911314559, Int.ofNat 143784384978679,
    Int.negSucc 66046615116367, Int.ofNat 4130486836569, Int.ofNat 19926581109898, Int.negSucc 18165619587155, Int.ofNat 9729270973530, Int.negSucc 3946719895583, Int.ofNat 1349706165567, Int.negSucc 347041781389,
    Int.ofNat 19710325071, Int.ofNat 8890811284, Int.ofNat 16026251117, Int.negSucc 1844636090, Int.negSucc 15207491544, Int.ofNat 29061425123, Int.negSucc 22483310686, Int.ofNat 14891527693,
    Int.negSucc 5026561907, Int.negSucc 14331151181, Int.ofNat 22239006608, Int.negSucc 24906555759, Int.ofNat 11929850971, Int.ofNat 11959719880, Int.negSucc 21719392489, Int.ofNat 19998421812,
    Int.negSucc 4977734834, Int.negSucc 18378876362, Int.ofNat 20880256556, Int.ofNat 177507474, Int.negSucc 14219081502, Int.ofNat 7618739628, Int.ofNat 3645964785, Int.negSucc 5321974064,
    Int.ofNat 762843045, Int.ofNat 1839019803, Int.negSucc 1047375012, Int.negSucc 250803463, Int.ofNat 472998202, Int.negSucc 111177192, Int.negSucc 109690632, Int.ofNat 85896931,
    Int.negSucc 6679605, Int.negSucc 22526888, Int.ofNat 13647671, Int.negSucc 1129717, Int.negSucc 2981187, Int.ofNat 1995688, Int.negSucc 456742, Int.negSucc 182665,
    Int.ofNat 212193, Int.negSucc 95469, Int.ofNat 19463, Int.ofNat 5000, Int.negSucc 6665, Int.ofNat 3617, Int.negSucc 1414, Int.ofNat 444,
    Int.negSucc 117, Int.ofNat 26, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4668488623429, Int.negSucc 4390649285086, Int.ofNat 7672681238638, Int.negSucc 42583898367585, Int.ofNat 91651433877076, Int.negSucc 106053816085381, Int.ofNat 61361563257422, Int.ofNat 13490476239199,
    Int.negSucc 67815564474459, Int.ofNat 77319195400291, Int.negSucc 55442954975271, Int.ofNat 28374173226427, Int.negSucc 10860661433582, Int.ofNat 3259546870321, Int.negSucc 800056778698, Int.ofNat 130491539987,
    Int.ofNat 15351680170, Int.negSucc 14712082560, Int.ofNat 12483677270, Int.negSucc 13778539720, Int.ofNat 14182483510, Int.negSucc 6007456898, Int.negSucc 6346946916, Int.ofNat 11634203186,
    Int.negSucc 17818569110, Int.ofNat 14402617802, Int.negSucc 5814917895, Int.negSucc 4680631936, Int.ofNat 16532810094, Int.negSucc 15463931183, Int.ofNat 5384765822, Int.ofNat 5610402061,
    Int.negSucc 14598868763, Int.ofNat 10964000295, Int.ofNat 3902547520, Int.negSucc 11573676975, Int.ofNat 4738958297, Int.ofNat 4266286506, Int.negSucc 4781960930, Int.ofNat 193135475,
    Int.ofNat 2108706525, Int.negSucc 1006297607, Int.negSucc 436832122, Int.ofNat 586929709, Int.negSucc 92361092, Int.negSucc 173501420, Int.ofNat 115109048, Int.ofNat 1827907,
    Int.negSucc 38291601, Int.ofNat 19850654, Int.ofNat 411702, Int.negSucc 5853208, Int.ofNat 3309857, Int.negSucc 480205, Int.negSucc 513485, Int.ofNat 432701,
    Int.negSucc 163893, Int.ofNat 17444, Int.ofNat 19877, Int.negSucc 16144, Int.ofNat 7394, Int.negSucc 2462, Int.ofNat 618, Int.negSucc 108,
    Int.ofNat 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10146087501564, Int.ofNat 2424783895024, Int.negSucc 49834752794532, Int.ofNat 77170176127534, Int.negSucc 53739142558118, Int.negSucc 10939619979079, Int.ofNat 76224509420287, Int.negSucc 105331909335369,
    Int.ofNat 92182172586660, Int.negSucc 57659832776539, Int.ofNat 26051562855800, Int.negSucc 7989115793976, Int.ofNat 1183896875010, Int.ofNat 333727129030, Int.negSucc 333055968994, Int.ofNat 133232979126,
    Int.negSucc 13822154681, Int.negSucc 6200022972, Int.negSucc 3934596894, Int.ofNat 1044777893, Int.ofNat 7326975641, Int.negSucc 13770956082, Int.ofNat 10715923368, Int.negSucc 7049386885,
    Int.ofNat 1628707648, Int.ofNat 5588853506, Int.negSucc 9416013005, Int.ofNat 11180311727, Int.negSucc 5804004562, Int.negSucc 3481125773, Int.ofNat 8441548885, Int.negSucc 8518195181,
    Int.ofNat 3099573554, Int.ofNat 5257275354, Int.negSucc 7835653084, Int.ofNat 1954002755, Int.ofNat 4203472642, Int.negSucc 3716246815, Int.negSucc 431386488, Int.ofNat 2178682291,
    Int.negSucc 799493439, Int.negSucc 659869107, Int.ofNat 654514374, Int.negSucc 20396276, Int.negSucc 254180560, Int.ofNat 131272368, Int.ofNat 26208553, Int.negSucc 58488367,
    Int.ofNat 22530969, Int.ofNat 5718243, Int.negSucc 9773793, Int.ofNat 4005252, Int.ofNat 231116, Int.negSucc 1137362, Int.ofNat 634962, Int.negSucc 136926,
    Int.negSucc 47878, Int.ofNat 56699, Int.negSucc 26731, Int.ofNat 7088, Int.negSucc 214, Int.negSucc 893, Int.ofNat 574, Int.negSucc 237,
    Int.ofNat 77, Int.negSucc 21, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 8881512909528, Int.negSucc 1210055328288, Int.ofNat 31461179254203, Int.negSucc 26133284688440, Int.negSucc 24111104794398, Int.ofNat 79387328519457, Int.negSucc 94776252114992, Int.ofNat 64300944161293,
    Int.negSucc 18200768049812, Int.negSucc 12386410394406, Int.ofNat 19580827825446, Int.negSucc 13747770289169, Int.ofNat 6547937480600, Int.negSucc 2421506237278, Int.ofNat 759326342397, Int.negSucc 173405210394,
    Int.negSucc 2940095372, Int.ofNat 17220107497, Int.negSucc 4153017941, Int.ofNat 2771189377, Int.negSucc 6879451459, Int.ofNat 4029963750, Int.ofNat 1943578848, Int.negSucc 5545313312,
    Int.ofNat 7522933706, Int.negSucc 5914358802, Int.ofNat 3276450937, Int.ofNat 947567705, Int.negSucc 5684221452, Int.ofNat 6226171413, Int.negSucc 3088704177, Int.negSucc 1285537338,
    Int.ofNat 4626412675, Int.negSucc 4077864285, Int.negSucc 134397867, Int.ofNat 3405652732, Int.negSucc 2305469002, Int.negSucc 869994799, Int.ofNat 1924221693, Int.negSucc 489702367,
    Int.negSucc 814943033, Int.ofNat 655529384, Int.ofNat 73407618, Int.negSucc 337091942, Int.ofNat 140440329, Int.ofNat 62737102, Int.negSucc 86244554, Int.ofNat 24141590,
    Int.ofNat 15695874, Int.negSucc 16457509, Int.ofNat 4677414, Int.ofNat 1979184, Int.negSucc 2450154, Int.ofNat 976861, Int.negSucc 3606, Int.negSucc 224818,
    Int.ofNat 144512, Int.negSucc 46962, Int.ofNat 2522, Int.ofNat 6974, Int.negSucc 5111, Int.ofNat 2330, Int.negSucc 818, Int.ofNat 235,
    Int.negSucc 57, Int.ofNat 11, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1554725737718, Int.ofNat 859027705635, Int.ofNat 10518119487508, Int.negSucc 33465297537904, Int.ofNat 53577778225196, Int.negSucc 49110141830558, Int.ofNat 15906192718866, Int.ofNat 25342969576868,
    Int.negSucc 49141726895035, Int.ofNat 47559569981378, Int.negSucc 31370977550557, Int.ofNat 15074021891139, Int.negSucc 5390619756656, Int.ofNat 1461877059838, Int.negSucc 304216662426, Int.ofNat 36476983086,
    Int.ofNat 5510950169, Int.negSucc 3311938291, Int.ofNat 118581712, Int.ofNat 760125157, Int.negSucc 2530212982, Int.ofNat 4753765609, Int.negSucc 4653314033, Int.ofNat 3731963419,
    Int.negSucc 1243753764, Int.negSucc 1342838487, Int.ofNat 3102095237, Int.negSucc 4128742963, Int.ofNat 2709451487, Int.ofNat 242695577, Int.negSucc 2455790926, Int.ofNat 2838807226,
    Int.negSucc 1306101117, Int.negSucc 1050361133, Int.ofNat 2203913630, Int.negSucc 999627657, Int.negSucc 1031352929, Int.ofNat 1416473325, Int.negSucc 112129494, Int.negSucc 865006770,
    Int.ofNat 541626474, Int.ofNat 192187673, Int.negSucc 385248689, Int.ofNat 117909222, Int.ofNat 106192074, Int.negSucc 107366671, Int.ofNat 19155223, Int.ofNat 27935207,
    Int.negSucc 22604684, Int.ofNat 4262778, Int.ofNat 4333922, Int.negSucc 3859871, Int.ofNat 1201816, Int.ofNat 241976, Int.negSucc 446746, Int.ofNat 232118,
    Int.negSucc 54738, Int.negSucc 10810, Int.ofNat 17295, Int.negSucc 9485, Int.ofNat 3477, Int.negSucc 905, Int.ofNat 141, Int.ofNat 7,
    Int.negSucc 15, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p6 : List (List Int) := [
  [
    Int.ofNat 6730366261079, Int.ofNat 631731182530, Int.negSucc 28437766436671, Int.ofNat 40664135495321, Int.negSucc 21298711801398, Int.negSucc 18178087530553, Int.ofNat 50993030463596, Int.negSucc 59115007598640,
    Int.ofNat 45095455425223, Int.negSucc 24007946410658, Int.ofNat 8349374818995, Int.negSucc 1156151000329, Int.negSucc 661900926475, Int.ofNat 602304684826, Int.negSucc 290423499341, Int.ofNat 86169622288,
    Int.negSucc 962653101, Int.negSucc 9626832855, Int.ofNat 1435467780, Int.negSucc 303420081, Int.ofNat 3248112903, Int.negSucc 2635041860, Int.ofNat 195947437, Int.ofNat 1726816309,
    Int.negSucc 2462888319, Int.ofNat 2107397010, Int.negSucc 1631393202, Int.ofNat 443388540, Int.ofNat 1164345137, Int.negSucc 1887194429, Int.ofNat 1239703609, Int.ofNat 130482299,
    Int.negSucc 1055882661, Int.ofNat 974876481, Int.negSucc 84350414, Int.negSucc 827153310, Int.ofNat 773174297, Int.ofNat 174584584, Int.negSucc 769468915, Int.ofNat 364074091,
    Int.ofNat 299445315, Int.negSucc 402234980, Int.ofNat 70439814, Int.ofNat 160815017, Int.negSucc 124079097, Int.ofNat 2758132, Int.ofNat 46947060, Int.negSucc 27928726,
    Int.ofNat 149074, Int.ofNat 8870909, Int.negSucc 5316757, Int.ofNat 675126, Int.ofNat 1018555, Int.negSucc 801274, Int.ofNat 256517, Int.ofNat 19370,
    Int.negSucc 66899, Int.ofNat 38850, Int.negSucc 12344, Int.ofNat 1096, Int.ofNat 1329, Int.negSucc 1027, Int.ofNat 472, Int.negSucc 167,
    Int.ofNat 49, Int.negSucc 12, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2792901667535, Int.negSucc 2266626763065, Int.ofNat 13044510026758, Int.negSucc 5529379061769, Int.negSucc 21282017902288, Int.ofNat 45040737707547, Int.negSucc 44951965427593, Int.ofNat 22779730073036,
    Int.ofNat 2632478128733, Int.negSucc 15786212420597, Int.ofNat 15466552789862, Int.negSucc 9355030626801, Int.ofNat 4060157950319, Int.negSucc 1378096715377, Int.ofNat 395760802392, Int.negSucc 84193968158,
    Int.negSucc 586766629, Int.ofNat 6958715602, Int.ofNat 399648945, Int.negSucc 1290514977, Int.ofNat 178023360, Int.negSucc 627763047, Int.ofNat 1592408240, Int.negSucc 1857258527,
    Int.ofNat 986473261, Int.negSucc 108404847, Int.negSucc 482080845, Int.ofNat 923567205, Int.negSucc 903723997, Int.ofNat 339636992, Int.ofNat 374945887, Int.negSucc 585740986,
    Int.ofNat 203584301, Int.ofNat 267697573, Int.negSucc 443398157, Int.ofNat 189002450, Int.ofNat 325218556, Int.negSucc 527930552, Int.ofNat 131441148, Int.ofNat 351355321,
    Int.negSucc 349832232, Int.ofNat 5731516, Int.ofNat 199935994, Int.negSucc 127518180, Int.negSucc 17604917, Int.ofNat 66405391, Int.negSucc 32607348, Int.negSucc 5520914,
    Int.ofNat 14834258, Int.negSucc 7174445, Int.negSucc 234666, Int.ofNat 2264025, Int.negSucc 1359475, Int.ofNat 269218, Int.ofNat 165407, Int.negSucc 171558,
    Int.ofNat 76626, Int.negSucc 15292, Int.negSucc 4720, Int.ofNat 5994, Int.negSucc 3273, Int.ofNat 1286, Int.negSucc 402, Int.ofNat 103,
    Int.negSucc 21, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2923587134334, Int.ofNat 1604425359058, Int.ofNat 10024596315022, Int.negSucc 23656089474406, Int.ofNat 29119014207994, Int.negSucc 18901868158367, Int.negSucc 3158364667849, Int.ofNat 23753340816293,
    Int.negSucc 31758123294880, Int.ofNat 26690083553225, Int.negSucc 16057453681825, Int.ofNat 7111838839475, Int.negSucc 2301407114082, Int.ofNat 523801197138, Int.negSucc 71981659953, Int.ofNat 674258742,
    Int.ofNat 235179275, Int.ofNat 1705432786, Int.negSucc 535751776, Int.ofNat 462867306, Int.negSucc 1352952353, Int.ofNat 1254204741, Int.negSucc 641394064, Int.ofNat 19510283,
    Int.ofNat 326614007, Int.negSucc 443093145, Int.ofNat 540561192, Int.negSucc 454802895, Int.ofNat 122334550, Int.ofNat 220669066, Int.negSucc 213904036, Int.negSucc 81132022,
    Int.ofNat 196290430, Int.negSucc 29712502, Int.negSucc 158256642, Int.ofNat 267361256, Int.negSucc 223112608, Int.negSucc 65089825, Int.ofNat 336734485, Int.negSucc 244906132,
    Int.negSucc 75806163, Int.ofNat 223831797, Int.negSucc 106593022, Int.negSucc 50664279, Int.ofNat 83621971, Int.negSucc 29647667, Int.negSucc 15653335, Int.ofNat 20776404,
    Int.negSucc 7335854, Int.negSucc 2257404, Int.ofNat 3671161, Int.negSucc 1664850, Int.ofNat 59407, Int.ofNat 390016, Int.negSucc 267355, Int.ofNat 85881,
    Int.ofNat 534, Int.negSucc 17326, Int.ofNat 11227, Int.negSucc 4380, Int.ofNat 1098, Int.negSucc 94, Int.negSucc 71, Int.ofNat 49,
    Int.negSucc 19, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3476989998105, Int.ofNat 1008367488326, Int.negSucc 15711039679567, Int.ofNat 19587301347222, Int.negSucc 5351332760406, Int.negSucc 17084113380613, Int.ofNat 31452519082855, Int.negSucc 30261269789023,
    Int.ofNat 18736109262848, Int.negSucc 6806892514872, Int.ofNat 153133640695, Int.ofNat 1590438584519, Int.negSucc 1198618924531, Int.ofNat 572730635887, Int.negSucc 214733831823, Int.ofNat 55632269397,
    Int.negSucc 409486141, Int.negSucc 5080129816, Int.negSucc 288743993, Int.ofNat 813577354, Int.ofNat 619777002, Int.negSucc 597278364, Int.negSucc 262549202, Int.ofNat 682631459,
    Int.negSucc 480606707, Int.ofNat 260801512, Int.negSucc 222297620, Int.ofNat 143353710, Int.ofNat 51064263, Int.negSucc 149739763, Int.ofNat 45456118, Int.ofNat 1279114,
    Int.ofNat 150413989, Int.negSucc 229126648, Int.ofNat 101569419, Int.ofNat 58811132, Int.negSucc 175886374, Int.ofNat 226118838, Int.negSucc 99840742, Int.negSucc 131935241,
    Int.ofNat 209140308, Int.negSucc 68809151, Int.negSucc 84485060, Int.ofNat 97074089, Int.negSucc 21132979, Int.negSucc 31018023, Int.ofNat 28458674, Int.negSucc 5828688,
    Int.negSucc 6553454, Int.ofNat 6035653, Int.negSucc 1737973, Int.negSucc 671362, Int.ofNat 904272, Int.negSucc 403652, Int.ofNat 38667, Int.ofNat 68048,
    Int.negSucc 52823, Int.ofNat 20735, Int.negSucc 3492, Int.negSucc 1452, Int.ofNat 1569, Int.negSucc 822, Int.ofNat 319, Int.negSucc 101,
    Int.ofNat 27, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 89228911852, Int.negSucc 1996101685146, Int.ofNat 3406245692695, Int.ofNat 3501725411026, Int.negSucc 16462223097878, Int.ofNat 24012218605347, Int.negSucc 18310416607469, Int.ofNat 3561655310211,
    Int.ofNat 9331884213980, Int.negSucc 13634983795497, Int.ofNat 10755120856589, Int.negSucc 5832122001625, Int.ofNat 2322810632463, Int.negSucc 717099467018, Int.ofNat 184519497306, Int.negSucc 36565071811,
    Int.ofNat 728683809, Int.ofNat 2092371350, Int.ofNat 273667562, Int.negSucc 684917554, Int.ofNat 334944831, Int.negSucc 263005587, Int.ofNat 410338992, Int.negSucc 416320138,
    Int.ofNat 246097585, Int.negSucc 89391581, Int.negSucc 19838461, Int.ofNat 136849685, Int.negSucc 205424158, Int.ofNat 160448430, Int.negSucc 102376012, Int.ofNat 124182415,
    Int.negSucc 87157618, Int.negSucc 79915647, Int.ofNat 190558889, Int.negSucc 158856623, Int.ofNat 76572919, Int.ofNat 34544876, Int.negSucc 151590857, Int.ofNat 149388534,
    Int.negSucc 8421124, Int.negSucc 108692553, Int.ofNat 89753279, Int.negSucc 1414059, Int.negSucc 45862736, Int.ofNat 31536868, Int.negSucc 1091429, Int.negSucc 11801575,
    Int.ofNat 8100775, Int.negSucc 1239314, Int.negSucc 1787816, Int.ofNat 1549044, Int.negSucc 519080, Int.negSucc 66651, Int.ofNat 174567, Int.negSucc 101931,
    Int.ofNat 30513, Int.ofNat 283, Int.negSucc 6053, Int.ofNat 4072, Int.negSucc 1773, Int.ofNat 587, Int.negSucc 153, Int.ofNat 30,
    Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2342239444696, Int.ofNat 751790550886, Int.ofNat 8149606216836, Int.negSucc 15073855109772, Int.ofNat 13737099077932, Int.negSucc 3523668743500, Int.negSucc 9656878528585, Int.ofNat 18148023773711,
    Int.negSucc 18555173328362, Int.ofNat 13258486906378, Int.negSucc 6947624522125, Int.ofNat 2637265408774, Int.negSucc 664970492304, Int.ofNat 66660293798, Int.ofNat 27563434233, Int.negSucc 13353756658,
    Int.negSucc 377164670, Int.ofNat 1699492476, Int.ofNat 250742647, Int.negSucc 148298014, Int.negSucc 610058307, Int.ofNat 515776747, Int.negSucc 78711778, Int.negSucc 108366073,
    Int.ofNat 86300697, Int.negSucc 99939116, Int.ofNat 209749688, Int.negSucc 258082512, Int.ofNat 151184102, Int.negSucc 3710319, Int.negSucc 36852264, Int.ofNat 45504293,
    Int.negSucc 140560987, Int.ofNat 183001292, Int.negSucc 63384294, Int.negSucc 66814060, Int.ofNat 106606172, Int.negSucc 108180833, Int.ofNat 64969740, Int.ofNat 41497963,
    Int.negSucc 111522348, Int.ofNat 65827176, Int.ofNat 25539166, Int.negSucc 58458441, Int.ofNat 27141485, Int.ofNat 9596575, Int.negSucc 18086816, Int.ofNat 8013748,
    Int.ofNat 1398221, Int.negSucc 3624168, Int.ofNat 1919066, Int.negSucc 185300, Int.negSucc 408843, Int.ofNat 317752, Int.negSucc 110936, Int.ofNat 1228,
    Int.ofNat 22773, Int.negSucc 15287, Int.ofNat 5854, Int.negSucc 1214, Int.negSucc 132, Int.ofNat 256, Int.negSucc 141, Int.ofNat 55,
    Int.negSucc 17, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1556952787646, Int.negSucc 29549633956, Int.negSucc 4784474282790, Int.ofNat 3563173830430, Int.ofNat 5134818232678, Int.negSucc 14505205130951, Int.ofNat 16964265887846, Int.negSucc 11555680732381,
    Int.ofNat 3475503235441, Int.ofNat 1928329505774, Int.negSucc 3275784091342, Int.ofNat 2330657504680, Int.negSucc 1109595584444, Int.ofNat 404050044783, Int.negSucc 123583351484, Int.ofNat 28612094549,
    Int.negSucc 782127885, Int.negSucc 2017816934, Int.negSucc 111097799, Int.ofNat 429786168, Int.ofNat 44562211, Int.negSucc 81309099, Int.negSucc 151593965, Int.ofNat 265830445,
    Int.negSucc 205165027, Int.ofNat 132775177, Int.negSucc 96403145, Int.ofNat 18864146, Int.ofNat 88885750, Int.negSucc 132752469, Int.ofNat 104655780, Int.negSucc 89505264,
    Int.ofNat 65025383, Int.ofNat 35358895, Int.negSucc 121739262, Int.ofNat 102522273, Int.negSucc 37605801, Int.negSucc 16391692, Int.ofNat 66966159, Int.negSucc 81730374,
    Int.ofNat 26234144, Int.ofNat 44713765, Int.negSucc 56276299, Int.ofNat 15333287, Int.ofNat 19759411, Int.negSucc 21286872, Int.ofNat 5655044, Int.ofNat 4907494,
    Int.negSucc 5395370, Int.ofNat 1858566, Int.ofNat 531136, Int.negSucc 923812, Int.ofNat 465883, Int.negSucc 63584, Int.negSucc 75768, Int.ofNat 66955,
    Int.negSucc 28797, Int.ofNat 5628, Int.ofNat 1841, Int.negSucc 2329, Int.ofNat 1302, Int.negSucc 531, Int.ofNat 175, Int.negSucc 48,
    Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 649486040413, Int.negSucc 538488856904, Int.negSucc 2166744514345, Int.ofNat 6493240227423, Int.negSucc 9565811061221, Int.ofNat 7928878503317, Int.negSucc 1498889835746, Int.negSucc 5763688559795,
    Int.ofNat 9541766280556, Int.negSucc 8794734323783, Int.ofNat 5635369702735, Int.negSucc 2632242315897, Int.ofNat 899345923185, Int.negSucc 223194878140, Int.ofNat 41356456925, Int.negSucc 6507471571,
    Int.ofNat 824928203, Int.ofNat 222023277, Int.negSucc 209823514, Int.negSucc 185624374, Int.ofNat 358132772, Int.negSucc 188449578, Int.ofNat 50946588, Int.negSucc 50277934,
    Int.ofNat 48583857, Int.ofNat 14279543, Int.negSucc 102600981, Int.ofNat 144216093, Int.negSucc 106770590, Int.ofNat 32681579, Int.ofNat 4632910, Int.negSucc 21285132,
    Int.ofNat 76015948, Int.negSucc 106667571, Int.ofNat 45403081, Int.ofNat 32337838, Int.negSucc 56532394, Int.ofNat 55035786, Int.negSucc 38960971, Int.negSucc 8783309,
    Int.ofNat 51901201, Int.negSucc 41958165, Int.negSucc 2038814, Int.ofNat 27130621, Int.negSucc 18427873, Int.negSucc 181319, Int.ofNat 8097795, Int.negSucc 5355988,
    Int.ofNat 611782, Int.ofNat 1410245, Int.negSucc 1135412, Int.ofNat 342119, Int.ofNat 86570, Int.negSucc 148401, Int.ofNat 79383, Int.negSucc 19642,
    Int.negSucc 3819, Int.ofNat 6541, Int.negSucc 3696, Int.ofNat 1349, Int.negSucc 315, Int.ofNat 16, Int.ofNat 26, Int.negSucc 16,
    Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc2_p7 : List (List Int) := [
  [
    Int.negSucc 1234629819075, Int.ofNat 1393413140635, Int.ofNat 496319711941, Int.negSucc 665963763508, Int.negSucc 1836985018413, Int.ofNat 5355727004594, Int.negSucc 7307412110366, Int.ofNat 6565967817381,
    Int.negSucc 4100470877474, Int.ofNat 1659932959366, Int.negSucc 253458270289, Int.negSucc 184545117421, Int.ofNat 172262286591, Int.negSucc 83296256194, Int.ofNat 30204220849, Int.negSucc 7926455158,
    Int.ofNat 402529928, Int.ofNat 600928795, Int.negSucc 82696439, Int.negSucc 28466120, Int.negSucc 49587622, Int.ofNat 26500809, Int.ofNat 38579826, Int.negSucc 79209055,
    Int.ofNat 87683810, Int.negSucc 83591522, Int.ofNat 68985352, Int.negSucc 26307494, Int.negSucc 31228568, Int.ofNat 61924469, Int.negSucc 56638869, Int.ofNat 51391866,
    Int.negSucc 39930157, Int.negSucc 10349296, Int.ofNat 59084623, Int.negSucc 55556316, Int.ofNat 24398902, Int.ofNat 2313004, Int.negSucc 27850086, Int.ofNat 40769639,
    Int.negSucc 20609965, Int.negSucc 14199366, Int.ofNat 26746608, Int.negSucc 12257821, Int.negSucc 5283856, Int.ofNat 9580426, Int.negSucc 4302302, Int.negSucc 875143,
    Int.ofNat 2151678, Int.negSucc 1136955, Int.ofNat 76917, Int.ofNat 285480, Int.negSucc 212021, Int.ofNat 66959, Int.ofNat 7641, Int.negSucc 20878,
    Int.ofNat 12454, Int.negSucc 4100, Int.ofNat 339, Int.ofNat 529, Int.negSucc 423, Int.ofNat 205, Int.negSucc 77, Int.ofNat 24,
    Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 433199438315, Int.negSucc 798456230150, Int.ofNat 1040538508465, Int.negSucc 2113188311222, Int.ofNat 3426695348739, Int.negSucc 3614310213433, Int.ofNat 2078378062002, Int.ofNat 267558528089,
    Int.negSucc 1940028155870, Int.ofNat 2253001120598, Int.negSucc 1618766900636, Int.ofNat 819901719787, Int.negSucc 302667492224, Int.ofNat 83943263414, Int.negSucc 19305585473, Int.ofNat 4043836148,
    Int.negSucc 355872556, Int.negSucc 292173770, Int.ofNat 83464279, Int.ofNat 123039451, Int.negSucc 131752872, Int.ofNat 49305910, Int.negSucc 22837021, Int.ofNat 42215473,
    Int.negSucc 35903323, Int.negSucc 2713337, Int.ofNat 43046569, Int.negSucc 60536298, Int.ofNat 51074467, Int.negSucc 26034630, Int.ofNat 6127743, Int.ofNat 9821795,
    Int.negSucc 36460873, Int.ofNat 50538345, Int.negSucc 27147729, Int.negSucc 7099363, Int.ofNat 23441336, Int.negSucc 27593856, Int.ofNat 22306710, Int.negSucc 1647124,
    Int.negSucc 19753671, Int.ofNat 20474651, Int.negSucc 4215631, Int.negSucc 8569350, Int.ofNat 8531475, Int.negSucc 2203988, Int.negSucc 1986990, Int.ofNat 2205392,
    Int.negSucc 813283, Int.negSucc 163802, Int.ofNat 359069, Int.negSucc 197308, Int.ofNat 37426, Int.ofNat 24684, Int.negSucc 25737, Int.ofNat 11900,
    Int.negSucc 2614, Int.negSucc 588, Int.ofNat 875, Int.negSucc 484, Int.ofNat 184, Int.negSucc 51, Int.ofNat 10, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 218191760221, Int.negSucc 440225070455, Int.ofNat 445290734017, Int.negSucc 474815330625, Int.ofNat 606046756040, Int.negSucc 868544191542, Int.ofNat 1139768599731, Int.negSucc 1220756867842,
    Int.ofNat 1028945287812, Int.negSucc 673864069876, Int.ofNat 339104679700, Int.negSucc 129599319459, Int.ofNat 37832941976, Int.negSucc 9079184987, Int.ofNat 1985285671, Int.negSucc 240929017,
    Int.negSucc 84464711, Int.negSucc 3247910, Int.ofNat 86996748, Int.negSucc 68046578, Int.ofNat 10259012, Int.ofNat 15714070, Int.negSucc 12548737, Int.ofNat 17902232,
    Int.negSucc 35251044, Int.ofNat 43488305, Int.negSucc 33963197, Int.ofNat 12474720, Int.ofNat 9708901, Int.negSucc 23466578, Int.ofNat 27725522, Int.negSucc 28691334,
    Int.ofNat 21352489, Int.ofNat 1141532, Int.negSucc 22208187, Int.ofNat 24952253, Int.negSucc 16023370, Int.ofNat 4344224, Int.ofNat 9304288, Int.negSucc 17558221,
    Int.ofNat 11731549, Int.ofNat 1834109, Int.negSucc 9149284, Int.ofNat 6348055, Int.negSucc 332722, Int.negSucc 2566217, Int.ofNat 1982430, Int.negSucc 460801,
    Int.negSucc 352159, Int.ofNat 392880, Int.negSucc 169082, Int.ofNat 7540, Int.ofNat 39395, Int.negSucc 29091, Int.ofNat 10787, Int.negSucc 993,
    Int.negSucc 1532, Int.ofNat 1216, Int.negSucc 538, Int.ofNat 156, Int.negSucc 22, Int.negSucc 6, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 281440643004, Int.ofNat 560073238014, Int.negSucc 551433226595, Int.ofNat 537004750691, Int.negSucc 514806587127, Int.ofNat 475337695776, Int.negSucc 405238474524, Int.ofNat 303464700181,
    Int.negSucc 190798860153, Int.ofNat 97012649632, Int.negSucc 38730569144, Int.ofNat 12021585581, Int.negSucc 3042493201, Int.ofNat 683007359, Int.negSucc 95866174, Int.negSucc 19692660,
    Int.negSucc 700112, Int.ofNat 16601733, Int.negSucc 1222518, Int.negSucc 22533196, Int.ofNat 31702601, Int.negSucc 26705422, Int.ofNat 22190498, Int.negSucc 19371412,
    Int.ofNat 11792562, Int.ofNat 1738225, Int.negSucc 15733972, Int.ofNat 23920390, Int.negSucc 24157795, Int.ofNat 17337032, Int.negSucc 7475133, Int.negSucc 3284516,
    Int.ofNat 14954058, Int.negSucc 20787103, Int.ofNat 14665479, Int.negSucc 2759945, Int.negSucc 6589152, Int.ofNat 11755071, Int.negSucc 11277584, Int.ofNat 3835874,
    Int.ofNat 5076689, Int.negSucc 7750022, Int.ofNat 3781005, Int.ofNat 1046070, Int.negSucc 2640146, Int.ofNat 1562067, Int.negSucc 125722, Int.negSucc 472657,
    Int.ofNat 385395, Int.negSucc 129854, Int.negSucc 20167, Int.ofNat 50309, Int.negSucc 30416, Int.ofNat 9080, Int.ofNat 658, Int.negSucc 2407,
    Int.ofNat 1513, Int.negSucc 573, Int.ofNat 122, Int.ofNat 10, Int.negSucc 23, Int.ofNat 13, Int.negSucc 5, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 84232786343, Int.negSucc 165392012681, Int.ofNat 156260160976, Int.negSucc 141338865642, Int.ofNat 121079687960, Int.negSucc 96296129889, Int.ofNat 68998910766, Int.negSucc 42926686572,
    Int.ofNat 22307274278, Int.negSucc 9341842132, Int.ofNat 3084107684, Int.negSucc 814286886, Int.ofNat 173797232, Int.negSucc 10958262, Int.negSucc 22549274, Int.ofNat 18209578,
    Int.negSucc 14789709, Int.ofNat 16969857, Int.negSucc 19740527, Int.ofNat 16205671, Int.negSucc 8441098, Int.ofNat 527981, Int.ofNat 5727759, Int.negSucc 11569759,
    Int.ofNat 16704887, Int.negSucc 18496136, Int.ofNat 15651897, Int.negSucc 8711235, Int.negSucc 9405, Int.ofNat 7839962, Int.negSucc 12619828, Int.ofNat 13861902,
    Int.negSucc 10688014, Int.ofNat 2757114, Int.ofNat 5606775, Int.negSucc 9490557, Int.ofNat 8618097, Int.negSucc 4523119, Int.negSucc 1361098, Int.ofNat 5696625,
    Int.negSucc 5335722, Int.ofNat 1475417, Int.ofNat 1807486, Int.negSucc 2318537, Int.ofNat 1050196, Int.ofNat 149141, Int.negSucc 520400, Int.ofNat 342094,
    Int.negSucc 84434, Int.negSucc 43218, Int.ofNat 56488, Int.negSucc 29516, Int.ofNat 6854, Int.ofNat 2223, Int.negSucc 3136, Int.ofNat 1731,
    Int.negSucc 582, Int.ofNat 81, Int.ofNat 43, Int.negSucc 41, Int.ofNat 20, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 14845981982, Int.ofNat 28832288329, Int.negSucc 26348248439, Int.ofNat 22510783004, Int.negSucc 17764118582, Int.ofNat 12695502430, Int.negSucc 7994685950, Int.ofNat 4285902666,
    Int.negSucc 1884366662, Int.ofNat 654416877, Int.negSucc 172603420, Int.ofNat 26904104, Int.ofNat 9394363, Int.negSucc 14665197, Int.ofNat 11098249, Int.negSucc 6522697,
    Int.ofNat 3594151, Int.ofNat 191539, Int.negSucc 4360771, Int.ofNat 9129816, Int.negSucc 12264409, Int.ofNat 13432066, Int.negSucc 12887637, Int.ofNat 10527649,
    Int.negSucc 6503089, Int.ofNat 960592, Int.ofNat 4680748, Int.negSucc 8934125, Int.ofNat 10692302, Int.negSucc 9444434, Int.ofNat 5760932, Int.negSucc 757590,
    Int.negSucc 4370761, Int.ofNat 7537400, Int.negSucc 7026533, Int.ofNat 3695281, Int.ofNat 341237, Int.negSucc 3533106, Int.ofNat 4549226, Int.negSucc 2815397,
    Int.negSucc 168940, Int.ofNat 1982487, Int.negSucc 1760761, Int.ofNat 551391, Int.ofNat 334997, Int.negSucc 501800, Int.ofNat 273834, Int.negSucc 38800,
    Int.negSucc 59646, Int.ofNat 57660, Int.negSucc 26549, Int.ofNat 4288, Int.ofNat 3585, Int.negSucc 3656, Int.ofNat 1848, Int.negSucc 560,
    Int.ofNat 36, Int.ofNat 75, Int.negSucc 58, Int.ofNat 27, Int.negSucc 10, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1882332022, Int.negSucc 3620135092, Int.ofNat 3211919580, Int.negSucc 2609572454, Int.ofNat 1916110145, Int.negSucc 1245284209, Int.ofNat 696401303, Int.negSucc 323083032,
    Int.ofNat 119376724, Int.negSucc 33415891, Int.ofNat 6594127, Int.negSucc 1053987, Int.ofNat 1828136, Int.negSucc 4314869, Int.ofNat 6606740, Int.negSucc 8344422,
    Int.ofNat 9416439, Int.negSucc 10056108, Int.ofNat 9725683, Int.negSucc 8408413, Int.ofNat 5915809, Int.negSucc 2744526, Int.negSucc 696885, Int.ofNat 4028978,
    Int.negSucc 6615016, Int.ofNat 7958333, Int.negSucc 7558101, Int.ofNat 5483468, Int.negSucc 2239951, Int.negSucc 1341333, Int.ofNat 4214870, Int.negSucc 5641671,
    Int.ofNat 5177313, Int.negSucc 2862022, Int.negSucc 215198, Int.ofNat 2570046, Int.negSucc 3423628, Int.ofNat 2689039, Int.negSucc 820271, Int.negSucc 1036499,
    Int.ofNat 1722353, Int.negSucc 1133311, Int.ofNat 145264, Int.ofNat 422970, Int.negSucc 432663, Int.ofNat 194143, Int.ofNat 1290, Int.negSucc 68397,
    Int.ofNat 54244, Int.negSucc 21989, Int.ofNat 1635, Int.ofNat 4638, Int.negSucc 3930, Int.ofNat 1851, Int.negSucc 504, Int.negSucc 10,
    Int.ofNat 103, Int.negSucc 72, Int.ofNat 33, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 189480783, Int.ofNat 361328038, Int.negSucc 312428196, Int.ofNat 243251730, Int.negSucc 168486191, Int.ofNat 102310889, Int.negSucc 53979576, Int.ofNat 25531279,
    Int.negSucc 12515988, Int.ofNat 8172902, Int.negSucc 7200000, Int.ofNat 7155618, Int.negSucc 7115726, Int.ofNat 6775847, Int.negSucc 5983100, Int.ofNat 4796182,
    Int.negSucc 3252658, Int.ofNat 1407246, Int.ofNat 620447, Int.negSucc 2642029, Int.ofNat 4366388, Int.negSucc 5524188, Int.ofNat 5915610, Int.negSucc 5420491,
    Int.ofNat 4044326, Int.negSucc 1977447, Int.negSucc 394903, Int.ofNat 2536318, Int.negSucc 3943886, Int.ofNat 4256366, Int.negSucc 3412004, Int.ofNat 1701657,
    Int.ofNat 354647, Int.negSucc 2026907, Int.ofNat 2669521, Int.negSucc 2184198, Int.ofNat 969544, Int.ofNat 383251, Int.negSucc 1242437, Int.ofNat 1232900,
    Int.negSucc 571436, Int.negSucc 126686, Int.ofNat 423804, Int.negSucc 334176, Int.ofNat 116200, Int.ofNat 31556, Int.negSucc 69536, Int.ofNat 47234,
    Int.negSucc 16516, Int.negSucc 825, Int.ofNat 5309, Int.negSucc 3951, Int.ofNat 1747, Int.negSucc 421, Int.negSucc 57, Int.ofNat 127,
    Int.negSucc 83, Int.ofNat 38, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p8 : List (List Int) := [
  [
    Int.ofNat 17830708, Int.negSucc 33958297, Int.ofNat 29224150, Int.negSucc 22815209, Int.ofNat 16191269, Int.negSucc 10736437, Int.ofNat 6964723, Int.negSucc 4796952,
    Int.ofNat 3564995, Int.negSucc 2731889, Int.ofNat 1923666, Int.negSucc 1049144, Int.ofNat 78395, Int.ofNat 967046, Int.negSucc 1999251, Int.ofNat 2969099,
    Int.negSucc 3745421, Int.ofNat 4280697, Int.negSucc 4434276, Int.ofNat 4178437, Int.negSucc 3455017, Int.ofNat 2335524, Int.negSucc 932695, Int.negSucc 569759,
    Int.ofNat 1920335, Int.negSucc 2882839, Int.ofNat 3237532, Int.negSucc 2905219, Int.ofNat 1959008, Int.negSucc 633596, Int.negSucc 705594, Int.ofNat 1690496,
    Int.negSucc 2046054, Int.ofNat 1685002, Int.negSucc 814127, Int.negSucc 156724, Int.ofNat 844972, Int.negSucc 1026101, Int.ofNat 706730, Int.negSucc 155954,
    Int.negSucc 261692, Int.ofNat 362225, Int.negSucc 227997, Int.ofNat 50276, Int.ofNat 49950, Int.negSucc 64193, Int.ofNat 37994, Int.negSucc 10873,
    Int.negSucc 2849, Int.ofNat 5570, Int.negSucc 3741, Int.ofNat 1552, Int.negSucc 319, Int.negSucc 101, Int.ofNat 144, Int.negSucc 89,
    Int.ofNat 41, Int.negSucc 15, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 727971, Int.ofNat 1289474, Int.negSucc 844275, Int.ofNat 227936, Int.ofNat 415204, Int.negSucc 996718, Int.ofNat 1472322, Int.negSucc 1874603,
    Int.ofNat 2226033, Int.negSucc 2556743, Int.ofNat 2843647, Int.negSucc 3075763, Int.ofNat 3208131, Int.negSucc 3216956, Int.ofNat 3061081, Int.negSucc 2725798,
    Int.ofNat 2200346, Int.negSucc 1500291, Int.ofNat 666630, Int.ofNat 233587, Int.negSucc 1101607, Int.ofNat 1828364, Int.negSucc 2302329, Int.ofNat 2438134,
    Int.negSucc 2194309, Int.ofNat 1598552, Int.negSucc 753279, Int.negSucc 169717, Int.ofNat 968951, Int.negSucc 1459391, Int.ofNat 1529687, Int.negSucc 1188565,
    Int.ofNat 562909, Int.ofNat 123530, Int.negSucc 626773, Int.ofNat 799127, Int.negSucc 640282, Int.ofNat 276692, Int.ofNat 90397, Int.negSucc 286043,
    Int.ofNat 268503, Int.negSucc 131878, Int.ofNat 2244, Int.ofNat 56775, Int.negSucc 54279, Int.ofNat 27980, Int.negSucc 5724, Int.negSucc 4270,
    Int.ofNat 5440, Int.negSucc 3345, Int.ofNat 1295, Int.negSucc 208, Int.negSucc 137, Int.ofNat 154, Int.negSucc 92, Int.ofNat 41,
    Int.negSucc 15, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1196783, Int.ofNat 2420282, Int.negSucc 2412447, Int.ofNat 2440530, Int.negSucc 2411997, Int.ofNat 2389131, Int.negSucc 2296750, Int.ofNat 2188428,
    Int.negSucc 2009677, Int.ofNat 1791780, Int.negSucc 1504913, Int.ofNat 1157996, Int.negSucc 756577, Int.ofNat 295159, Int.ofNat 181219, Int.negSucc 679845,
    Int.ofNat 1124867, Int.negSucc 1514757, Int.ofNat 1767403, Int.negSucc 1874088, Int.ofNat 1784989, Int.negSucc 1506415, Int.ofNat 1057250, Int.negSucc 486510,
    Int.negSucc 115855, Int.ofNat 660261, Int.negSucc 1040904, Int.ofNat 1189732, Int.negSucc 1080096, Int.ofNat 746857, Int.negSucc 285874, Int.negSucc 174104,
    Int.ofNat 505172, Int.negSucc 622352, Int.ofNat 520210, Int.negSucc 274019, Int.ofNat 569, Int.ofNat 190180, Int.negSucc 240274, Int.ofNat 170267,
    Int.negSucc 56960, Int.negSucc 26623, Int.ofNat 54216, Int.negSucc 42033, Int.ofNat 18487, Int.negSucc 1548, Int.negSucc 5025, Int.ofNat 4983,
    Int.negSucc 2826, Int.ofNat 1008, Int.negSucc 101, Int.negSucc 164, Int.ofNat 156, Int.negSucc 90, Int.ofNat 40, Int.negSucc 15,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 174382, Int.negSucc 338255, Int.ofNat 297394, Int.negSucc 234192, Int.ofNat 140588, Int.negSucc 23180, Int.negSucc 121071, Int.ofNat 286959,
    Int.negSucc 469865, Int.ofNat 665654, Int.negSucc 859884, Int.ofNat 1048063, Int.negSucc 1206042, Int.ofNat 1328461, Int.negSucc 1386520, Int.ofNat 1376566,
    Int.negSucc 1276288, Int.ofNat 1090430, Int.negSucc 817492, Int.ofNat 478952, Int.negSucc 103083, Int.negSucc 270229, Int.ofNat 591720, Int.negSucc 818595,
    Int.ofNat 911873, Int.negSucc 857792, Int.ofNat 665353, Int.negSucc 374375, Int.ofNat 47682, Int.ofNat 242438, Int.negSucc 430925, Int.ofNat 481422,
    Int.negSucc 396844, Int.ofNat 220876, Int.negSucc 23576, Int.negSucc 126957, Int.ofNat 190054, Int.negSucc 164829, Int.ofNat 86978, Int.negSucc 7193,
    Int.negSucc 38757, Int.ofNat 45499, Int.negSucc 29568, Int.ofNat 10454, Int.ofNat 1412, Int.negSucc 5156, Int.ofNat 4295, Int.negSucc 2250,
    Int.ofNat 722, Int.negSucc 6, Int.negSucc 179, Int.ofNat 152, Int.negSucc 85, Int.ofNat 38, Int.negSucc 14, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 529512, Int.negSucc 1076410, Int.ofNat 1066295, Int.negSucc 1088340, Int.ofNat 1081984, Int.negSucc 1099746, Int.ofNat 1087453, Int.negSucc 1085789,
    Int.ofNat 1052382, Int.negSucc 1011877, Int.ofNat 939376, Int.negSucc 841448, Int.ofNat 715200, Int.negSucc 551512, Int.ofNat 370596, Int.negSucc 155543,
    Int.negSucc 55158, Int.ofNat 275143, Int.negSucc 459504, Int.ofNat 611115, Int.negSucc 695568, Int.ofNat 708738, Int.negSucc 642605, Int.ofNat 500961,
    Int.negSucc 307548, Int.ofNat 86043, Int.ofNat 121619, Int.negSucc 282203, Int.ofNat 366454, Int.negSucc 363002, Int.ofNat 281961, Int.negSucc 151566,
    Int.ofNat 12457, Int.ofNat 95811, Int.negSucc 147696, Int.ofNat 139971, Int.negSucc 90295, Int.ofNat 28032, Int.ofNat 19394, Int.negSucc 38754,
    Int.ofNat 33994, Int.negSucc 18506, Int.ofNat 4382, Int.ofNat 3150, Int.negSucc 4788, Int.ofNat 3484, Int.negSucc 1681, Int.ofNat 464,
    Int.ofNat 67, Int.negSucc 183, Int.ofNat 141, Int.negSucc 77, Int.ofNat 34, Int.negSucc 13, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 276984, Int.ofNat 554910, Int.negSucc 533277, Int.ofNat 512345, Int.negSucc 469138, Int.ofNat 423459, Int.negSucc 356889, Int.ofNat 283910,
    Int.negSucc 193944, Int.ofNat 95011, Int.ofNat 12807, Int.negSucc 128013, Int.ofNat 238824, Int.negSucc 349035, Int.ofNat 437542, Int.negSucc 511344,
    Int.ofNat 546798, Int.negSucc 552363, Int.ofNat 511761, Int.negSucc 434848, Int.ofNat 321227, Int.negSucc 183523, Int.ofNat 37972, Int.ofNat 100303,
    Int.negSucc 209020, Int.ofNat 276444, Int.negSucc 291466, Int.ofNat 255876, Int.negSucc 180254, Int.ofNat 83218, Int.ofNat 11473, Int.negSucc 82795,
    Int.ofNat 117093, Int.negSucc 112530, Int.ofNat 78995, Int.negSucc 33655, Int.negSucc 5948, Int.ofNat 28371, Int.negSucc 31761, Int.ofNat 22493,
    Int.negSucc 9801, Int.ofNat 348, Int.ofNat 3841, Int.negSucc 4087, Int.ofNat 2654, Int.negSucc 1166, Int.ofNat 250, Int.ofNat 118,
    Int.negSucc 176, Int.ofNat 126, Int.negSucc 67, Int.ofNat 30, Int.negSucc 11, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 121434, Int.ofNat 254487, Int.negSucc 252925, Int.ofNat 273654, Int.negSucc 281384, Int.ofNat 308360, Int.negSucc 322628, Int.ofNat 350522,
    Int.negSucc 365988, Int.ofNat 386601, Int.negSucc 394961, Int.ofNat 397805, Int.negSucc 388639, Int.ofNat 363496, Int.negSucc 327467, Int.ofNat 269435,
    Int.negSucc 204166, Int.ofNat 119974, Int.negSucc 36523, Int.negSucc 51877, Int.ofNat 127312, Int.negSucc 187647, Int.ofNat 223067, Int.negSucc 228939,
    Int.ofNat 206971, Int.negSucc 158460, Int.ofNat 94868, Int.negSucc 25969, Int.negSucc 34614, Int.ofNat 76585, Int.negSucc 94206, Int.ofNat 87398,
    Int.negSucc 62561, Int.ofNat 29746, Int.ofNat 342, Int.negSucc 19961, Int.ofNat 26441, Int.negSucc 22222, Int.ofNat 12821, Int.negSucc 3742,
    Int.negSucc 1889, Int.ofNat 3760, Int.negSucc 3229, Int.ofNat 1889, Int.negSucc 737, Int.ofNat 88, Int.ofNat 145, Int.negSucc 161,
    Int.ofNat 108, Int.negSucc 57, Int.ofNat 25, Int.negSucc 9, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 181980, Int.negSucc 371096, Int.ofNat 359161, Int.negSucc 360438, Int.ofNat 343215, Int.negSucc 336102, Int.ofNat 311968, Int.negSucc 293140,
    Int.ofNat 260239, Int.negSucc 226975, Int.ofNat 184601, Int.negSucc 136855, Int.ofNat 87103, Int.negSucc 29693, Int.negSucc 21204, Int.ofNat 77529,
    Int.negSucc 119231, Int.ofNat 159533, Int.negSucc 180107, Int.ofNat 190799, Int.negSucc 182111, Int.ofNat 158960, Int.negSucc 123239, Int.ofNat 77240,
    Int.negSucc 30332, Int.negSucc 14726, Int.ofNat 48969, Int.negSucc 69716, Int.ofNat 74659, Int.negSucc 64993, Int.ofNat 45404, Int.negSucc 21584,
    Int.negSucc 93, Int.ofNat 15000, Int.negSucc 21166, Int.ofNat 19548, Int.negSucc 13201, Int.ofNat 5789, Int.negSucc 101, Int.negSucc 2762,
    Int.ofNat 3212, Int.negSucc 2364, Int.ofNat 1243, Int.negSucc 408, Int.negSucc 20, Int.ofNat 153, Int.negSucc 141, Int.ofNat 90,
    Int.negSucc 46, Int.ofNat 20, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p9 : List (List Int) := [
  [
    Int.negSucc 46321, Int.ofNat 89106, Int.negSucc 86511, Int.ofNat 76796, Int.negSucc 67971, Int.ofNat 52040, Int.negSucc 37036, Int.ofNat 15419,
    Int.ofNat 4891, Int.negSucc 30269, Int.ofNat 53333, Int.negSucc 78442, Int.ofNat 99478, Int.negSucc 118215, Int.ofNat 130727, Int.negSucc 136427,
    Int.ofNat 134405, Int.negSucc 122980, Int.ofNat 104499, Int.negSucc 78001, Int.ofNat 48267, Int.negSucc 16210, Int.negSucc 12964, Int.ofNat 37051,
    Int.negSucc 52913, Int.ofNat 59132, Int.negSucc 56175, Int.ofNat 45189, Int.negSucc 29548, Int.ofNat 12502, Int.ofNat 2390, Int.negSucc 12572,
    Int.ofNat 17020, Int.negSucc 16204, Int.ofNat 11873, Int.negSucc 6279, Int.ofNat 1398, Int.ofNat 1651, Int.negSucc 2745, Int.ofNat 2464,
    Int.negSucc 1596, Int.ofNat 742, Int.negSucc 178, Int.negSucc 83, Int.ofNat 145, Int.negSucc 118, Int.ofNat 72, Int.negSucc 36,
    Int.ofNat 15, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49012, Int.ofNat 105266, Int.negSucc 98913, Int.ofNat 106508, Int.negSucc 101126, Int.ofNat 108020, Int.negSucc 103286, Int.ofNat 107897,
    Int.negSucc 103111, Int.ofNat 103498, Int.negSucc 97617, Int.ofNat 91946, Int.negSucc 83762, Int.ofNat 71130, Int.negSucc 59753, Int.ofNat 41194,
    Int.negSucc 26896, Int.ofNat 6037, Int.ofNat 8872, Int.negSucc 26303, Int.ofNat 37493, Int.negSucc 45859, Int.ofNat 48846, Int.negSucc 45869,
    Int.ofNat 39399, Int.negSucc 28290, Int.ofNat 16527, Int.negSucc 4575, Int.negSucc 5060, Int.ofNat 11282, Int.negSucc 13864, Int.ofNat 12969,
    Int.negSucc 9804, Int.ofNat 5670, Int.negSucc 1841, Int.negSucc 849, Int.ofNat 2139, Int.negSucc 2262, Int.ofNat 1712, Int.negSucc 981,
    Int.ofNat 385, Int.negSucc 32, Int.negSucc 110, Int.ofNat 127, Int.negSucc 94, Int.ofNat 55, Int.negSucc 27, Int.ofNat 12,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 51515, Int.negSucc 106297, Int.ofNat 100986, Int.negSucc 101828, Int.ofNat 94531, Int.negSucc 92273, Int.ofNat 82885, Int.negSucc 76800,
    Int.ofNat 65356, Int.negSucc 55118, Int.ofNat 42150, Int.negSucc 28401, Int.ofNat 15204, Int.ofNat 38, Int.negSucc 11445, Int.ofNat 24924,
    Int.negSucc 32293, Int.ofNat 40472, Int.negSucc 42204, Int.ofNat 42902, Int.negSucc 38925, Int.ofNat 32760, Int.negSucc 24909, Int.ofNat 15414,
    Int.negSucc 6972, Int.negSucc 1117, Int.ofNat 6720, Int.negSucc 10164, Int.ofNat 11170, Int.negSucc 10007, Int.ofNat 7564, Int.negSucc 4501,
    Int.ofNat 1652, Int.ofNat 467, Int.negSucc 1634, Int.ofNat 1927, Int.negSucc 1629, Int.ofNat 1075, Int.negSucc 536, Int.ofNat 153,
    Int.ofNat 47, Int.negSucc 113, Int.ofNat 105, Int.negSucc 72, Int.ofNat 41, Int.negSucc 20, Int.ofNat 8, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17977, Int.ofNat 34191, Int.negSucc 34396, Int.ofNat 31066, Int.negSucc 29633, Int.ofNat 24701, Int.negSucc 21543, Int.ofNat 15121,
    Int.negSucc 10339, Int.ofNat 2939, Int.ofNat 2912, Int.negSucc 10199, Int.ofNat 15943, Int.negSucc 21499, Int.ofNat 25477, Int.negSucc 27652,
    Int.ofNat 28337, Int.negSucc 26320, Int.ofNat 23254, Int.negSucc 17855, Int.ofNat 12285, Int.negSucc 5893, Int.ofNat 365, Int.ofNat 4257,
    Int.negSucc 7383, Int.ofNat 8755, Int.negSucc 8767, Int.ofNat 7422, Int.negSucc 5453, Int.ofNat 3192, Int.negSucc 1132, Int.negSucc 398,
    Int.ofNat 1302, Int.negSucc 1593, Int.ofNat 1434, Int.negSucc 1038, Int.ofNat 598, Int.negSucc 242, Int.ofNat 20, Int.ofNat 80,
    Int.negSucc 100, Int.ofNat 81, Int.negSucc 53, Int.ofNat 29, Int.negSucc 14, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5068, Int.ofNat 13664, Int.negSucc 10336, Int.ofNat 13885, Int.negSucc 10922, Int.ofNat 14257, Int.negSucc 11830, Int.ofNat 14618,
    Int.negSucc 12862, Int.ofNat 14665, Int.negSucc 13594, Int.ofNat 13939, Int.negSucc 13343, Int.ofNat 11903, Int.negSucc 11333, Int.ofNat 8202,
    Int.negSucc 7160, Int.ofNat 3072, Int.negSucc 1399, Int.negSucc 2347, Int.ofNat 4163, Int.negSucc 6261, Int.ofNat 7282, Int.negSucc 7216,
    Int.ofNat 6826, Int.negSucc 5257, Int.ofNat 3815, Int.negSucc 2040, Int.ofNat 599, Int.ofNat 451, Int.negSucc 1111, Int.ofNat 1303,
    Int.negSucc 1206, Int.ofNat 920, Int.negSucc 580, Int.ofNat 281, Int.negSucc 70, Int.negSucc 44, Int.ofNat 85, Int.negSucc 81,
    Int.ofNat 60, Int.negSucc 37, Int.ofNat 20, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10091, Int.negSucc 22599, Int.ofNat 19725, Int.negSucc 21530, Int.ofNat 18329, Int.negSucc 19327, Int.ofNat 15951, Int.negSucc 15938,
    Int.ofNat 12598, Int.negSucc 11444, Int.ofNat 8428, Int.negSucc 6192, Int.ofNat 3812, Int.negSucc 848, Int.negSucc 666, Int.ofNat 3695,
    Int.negSucc 4300, Int.ofNat 6588, Int.negSucc 6435, Int.ofNat 7353, Int.negSucc 6684, Int.ofNat 6139, Int.negSucc 5165, Int.ofNat 3716,
    Int.negSucc 2638, Int.ofNat 1187, Int.negSucc 293, Int.negSucc 506, Int.ofNat 931, Int.negSucc 1040, Int.ofNat 984, Int.negSucc 761,
    Int.ofNat 508, Int.negSucc 272, Int.ofNat 93, Int.ofNat 15, Int.negSucc 65, Int.ofNat 74, Int.negSucc 61, Int.ofNat 42,
    Int.negSucc 25, Int.ofNat 13, Int.negSucc 6, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6668, Int.ofNat 13960, Int.negSucc 12917, Int.ofNat 13060, Int.negSucc 11638, Int.ofNat 11224, Int.negSucc 9474, Int.ofNat 8453,
    Int.negSucc 6482, Int.ofNat 4901, Int.negSucc 2917, Int.ofNat 985, Int.ofNat 701, Int.negSucc 2592, Int.ofNat 3649, Int.negSucc 5016,
    Int.ofNat 5235, Int.negSucc 5709, Int.ofNat 5151, Int.negSucc 4698, Int.ofNat 3707, Int.negSucc 2694, Int.ofNat 1722, Int.negSucc 719,
    Int.ofNat 79, Int.ofNat 492, Int.negSucc 730, Int.ofNat 818, Int.negSucc 759, Int.ofNat 590, Int.negSucc 410, Int.ofNat 230,
    Int.negSucc 91, Int.negSucc 0, Int.ofNat 48, Int.negSucc 63, Int.ofNat 57, Int.negSucc 43, Int.ofNat 28, Int.negSucc 16,
    Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2702, Int.negSucc 4922, Int.ofNat 5226, Int.negSucc 4573, Int.ofNat 4673, Int.negSucc 3849, Int.ofNat 3711, Int.negSucc 2737,
    Int.ofNat 2344, Int.negSucc 1296, Int.ofNat 692, Int.ofNat 278, Int.negSucc 957, Int.ofNat 1641, Int.negSucc 2183, Int.ofNat 2396,
    Int.negSucc 2595, Int.ofNat 2299, Int.negSucc 2088, Int.ofNat 1465, Int.negSucc 993, Int.ofNat 376, Int.ofNat 68, Int.negSucc 403,
    Int.ofNat 609, Int.negSucc 625, Int.ofNat 590, Int.negSucc 450, Int.ofNat 315, Int.negSucc 181, Int.ofNat 71, Int.negSucc 3,
    Int.negSucc 38, Int.ofNat 52, Int.negSucc 51, Int.ofNat 41, Int.negSucc 29, Int.ofNat 18, Int.negSucc 10, Int.ofNat 5,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHB_ccc2_M : List (List Int) := st_LHB_ccc2_p0 ++ st_LHB_ccc2_p1 ++ st_LHB_ccc2_p2 ++ st_LHB_ccc2_p3 ++ st_LHB_ccc2_p4 ++ st_LHB_ccc2_p5 ++ st_LHB_ccc2_p6 ++ st_LHB_ccc2_p7 ++ st_LHB_ccc2_p8 ++ st_LHB_ccc2_p9
def st_LHB_ccc2 : List (List Int) × Nat := (st_LHB_ccc2_M, 1612641269168503060)
private theorem cert_LHB_ccc2_s0 :
    bsCheckConv80Slice (bsPrepC2 false 8 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 0 (st_LHB_ccc2).1 1612233115974078496 = true := by decide +kernel
private theorem cert_LHB_ccc2_s1 :
    bsCheckConv80Slice (bsPrepC2 false 8 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 16 (st_LHB_ccc2).1 216442760958657 = true := by decide +kernel
private theorem cert_LHB_ccc2_s2 :
    bsCheckConv80Slice (bsPrepC2 false 8 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 32 (st_LHB_ccc2).1 4804673488486 = true := by decide +kernel
private theorem cert_LHB_ccc2_s3 :
    bsCheckConv80Slice (bsPrepC2 false 8 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 48 (st_LHB_ccc2).1 34291686166 = true := by decide +kernel
private theorem cert_LHB_ccc2_s4 :
    bsCheckConv80Slice (bsPrepC2 false 8 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 64 (st_LHB_ccc2).1 147038 = true := by decide +kernel
private theorem cert_LHB_ccc2_sj :
    bsCheckConv80Join (bsPrepC2 false 8 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) st_LHB_ccc2 1612233115974078496 216442760958657 4804673488486 34291686166 147038 = true := by decide +kernel

theorem cert_LHB_ccc2 :
    bTube2DEq (fStageC2Chunk false 8 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_ccc2 = true :=
  cert_fStageC2Chunk_split5 false 8 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs st_LHB_ccc2
    1612233115974078496 216442760958657 4804673488486 34291686166 147038 cert_LHB_ccc2_s0 cert_LHB_ccc2_s1 cert_LHB_ccc2_s2 cert_LHB_ccc2_s3 cert_LHB_ccc2_s4 cert_LHB_ccc2_sj

end TruthMines.UnconditionalPrimeGaps
