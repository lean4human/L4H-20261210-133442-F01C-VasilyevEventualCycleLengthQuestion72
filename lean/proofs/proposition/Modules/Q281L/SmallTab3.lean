import Q281L.Small
import Q281L.ListChunk

/-! Explicit plain cycles, part 3 of the table for lengths 169 to 725 (round5/gen_small.py from the T4516
witnesses), checked by `decide +kernel` one cycle at a time to keep the kernel's memory small. -/

namespace Q281L

def smallTab3 : List SmallW := [
  { l := 349, y := 47, m := 128, w := 134774492857685131466449532222814502671, j := 0, a0 := 220 },
  { l := 350, y := 16, m := 205, w := 24752075902394089962082848570190156516396227695984760493865983, j := 0, a0 := 220 },
  { l := 351, y := 61, m := 148, w := 19807040628566084398385987251, j := 0, a0 := 221 },
  { l := 352, y := 71, m := 149, w := 178405961588246252782885974410588388750947947, j := 0, a0 := 222 },
  { l := 353, y := 54, m := 122, w := 488237818506165723617348138061254527, j := 0, a0 := 222 },
  { l := 354, y := 8, m := 133, w := 2722258940438110108619911905613403634141, j := 0, a0 := 223 },
  { l := 355, y := 73, m := 184, w := 1907373613822566566073152382851088477418022243174250420, j := 0, a0 := 223 },
  { l := 356, y := 23, m := 147, w := 83723754121961542046425634804417251732467613, j := 0, a0 := 224 },
  { l := 357, y := 9, m := 120, w := 503652795278482742877265458521662959, j := 0, a0 := 225 },
  { l := 358, y := 16, m := 256, w := 28226196239124643115833273851931048242470737638310921170017184482762510203903, j := 0, a0 := 225 },
  { l := 359, y := 61, m := 161, w := 1272748129970539723953533553885153372267700289203, j := 0, a0 := 226 },
  { l := 360, y := 27, m := 154, w := 5708990770823880089052351181138828440024739315, j := 0, a0 := 227 },
  { l := 361, y := 46, m := 140, w := 336516582362039937314528296361812514733467, j := 0, a0 := 227 },
  { l := 362, y := 55, m := 227, w := 52233350674012681126995536795378791472838302550306903988742363474942, j := 0, a0 := 228 },
  { l := 363, y := 51, m := 131, w := 680564733841881762630027673380235247615, j := 0, a0 := 229 },
  { l := 364, y := 11, m := 211, w := 1544123087192975761138257517724306945165498454537344957814914791, j := 0, a0 := 229 },
  { l := 365, y := 26, m := 240, w := 615919719636068740923812281799434373395088537481179597313070737284067197, j := 0, a0 := 230 },
  { l := 366, y := 25, m := 195, w := 8463195304941325065170151438921136119429252432771736858096, j := 0, a0 := 230 },
  { l := 367, y := 13, m := 106, w := 20282409905883125327602766016376, j := 0, a0 := 231 },
  { l := 368, y := 21, m := 143, w := 9903520314283042199192993774, j := 0, a0 := 232 },
  { l := 369, y := 22, m := 196, w := 46292103090391420897519626744551267545511207282988495110511, j := 0, a0 := 232 },
  { l := 370, y := 9, m := 245, w := 19709431028354199709561993017581899948642833199397747114018263593090150331, j := 0, a0 := 233 },
  { l := 371, y := 54, m := 147, w := 44601490397061563195721493602647097187693275, j := 0, a0 := 234 },
  { l := 372, y := 30, m := 236, w := 54268575843601784227752851694142796080519773110390688297705905175134139, j := 0, a0 := 234 },
  { l := 373, y := 11, m := 245, w := 23665843655884886918694819136112759683510160912432145886711557364647706103, j := 0, a0 := 235 },
  { l := 374, y := 37, m := 153, w := 1406994765342540942835981388941709646988082138, j := 0, a0 := 235 },
  { l := 375, y := 30, m := 221, w := 1573173062073020371872274385537454827759883391404178007109559910383, j := 0, a0 := 236 },
  { l := 376, y := 12, m := 147, w := 158456325028528675187087900398, j := 0, a0 := 237 },
  { l := 377, y := 25, m := 92, w := 2108082657953049320689167856, j := 0, a0 := 237 },
  { l := 378, y := 20, m := 232, w := 391577341294991000754125158178300856410577112197235185483682303259647, j := 0, a0 := 238 },
  { l := 379, y := 28, m := 157, w := 86469341043209703616177920440897440783694477307, j := 0, a0 := 239 },
  { l := 380, y := 50, m := 151, w := 645222142908813731667996200439766633641009243, j := 0, a0 := 239 },
  { l := 381, y := 90, m := 159, w := 267135857013824299535926659489109343172928930623, j := 0, a0 := 240 },
  { l := 382, y := 23, m := 274, w := 4719191178492013397259198754344761953345231988455882267344069213902459366402918333, j := 1, a0 := 241 },
  { l := 383, y := 26, m := 152, w := 2679160131902769345485620313741352055438963635, j := 0, a0 := 241 },
  { l := 384, y := 12, m := 155, w := 21408715390589398532786939598799777419917000430, j := 0, a0 := 242 },
  { l := 385, y := 73, m := 118, w := 92725945008277812788242867660322740, j := 0, a0 := 242 },
  { l := 386, y := 82, m := 345, w := 15651692529354833285160230891750452062261567172286180243535995581624493011662394691067860209247452954159, j := 0, a0 := 243 },
  { l := 387, y := 34, m := 153, w := 647810370068553270253973259373222703931375607, j := 0, a0 := 244 },
  { l := 388, y := 75, m := 177, w := 1285931939519136129761927734754492494327398553022509, j := 0, a0 := 244 },
  { l := 389, y := 9, m := 221, w := 1428047051347863417966889410057120138872492810121550534559613710267, j := 0, a0 := 245 },
  { l := 390, y := 66, m := 156, w := 34253944624943037779224163380902584021537521499, j := 0, a0 := 246 },
  { l := 391, y := 11, m := 154, w := 10716640527611077381942481254965408221755854543, j := 0, a0 := 246 },
  { l := 392, y := 11, m := 228, w := 186791886718101817755956606231721146086441170651038218959459003907575, j := 0, a0 := 247 },
  { l := 393, y := 109, m := 213, w := 1901855006251033276985430974234256850204321354596158861832171486, j := 0, a0 := 247 },
  { l := 394, y := 11, m := 174, w := 5986310706507420888258158192113828170333247852215235, j := 0, a0 := 248 },
  { l := 395, y := 51, m := 169, w := 292066582749761840496878534630896573340171703836667, j := 0, a0 := 249 },
  { l := 396, y := 22, m := 269, w := 397046970837010418970517418727497169566341607822631196884871327603085329202381167, j := 0, a0 := 249 },
  { l := 397, y := 11, m := 174, w := 3459454103451268159888842954813766209925818392723447, j := 0, a0 := 250 },
  { l := 398, y := 78, m := 169, w := 280608314367533365487404346416353968304435376123350, j := 0, a0 := 251 },
  { l := 399, y := 61, m := 179, w := 178441952744195334806075942934836587666160355435863643, j := 0, a0 := 251 },
  { l := 400, y := 95, m := 178, w := 82871298981943355217323839394356512373730018448105259, j := 0, a0 := 252 },
  { l := 401, y := 218, m := 276, w := 60675848103809309571551086696900291991836271060137963877652807485537197450757782771, j := 1, a0 := 253 },
  { l := 402, y := 99, m := 39, w := 68165023648, j := 0, a0 := 253 },
  { l := 403, y := 26, m := 189, w := 121988232805620881367880136168420703815732166548767829885, j := 0, a0 := 254 },
  { l := 404, y := 25, m := 187, w := 28339848015472788765809401485834372791712304273190481392, j := 0, a0 := 254 },
  { l := 405, y := 11, m := 199, w := 399743299966517536089969541353247070119595341353025635827703, j := 0, a0 := 255 },
  { l := 406, y := 15, m := 172, w := 2431938724518622457189005776273601851840095833815803, j := 0, a0 := 256 },
  { l := 407, y := 54, m := 180, w := 603001187923010646716014060092920229392352344202530687, j := 0, a0 := 256 },
  { l := 408, y := 20, m := 187, w := 71708735591456724149807061222515793568485664347465266175, j := 0, a0 := 257 }
]

theorem smallTab3_c0 : ((smallTab3.drop 0).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c1 : ((smallTab3.drop 1).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c2 : ((smallTab3.drop 2).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c3 : ((smallTab3.drop 3).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c4 : ((smallTab3.drop 4).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c5 : ((smallTab3.drop 5).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c6 : ((smallTab3.drop 6).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c7 : ((smallTab3.drop 7).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c8 : ((smallTab3.drop 8).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c9 : ((smallTab3.drop 9).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c10 : ((smallTab3.drop 10).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c11 : ((smallTab3.drop 11).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c12 : ((smallTab3.drop 12).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c13 : ((smallTab3.drop 13).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c14 : ((smallTab3.drop 14).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c15 : ((smallTab3.drop 15).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c16 : ((smallTab3.drop 16).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c17 : ((smallTab3.drop 17).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c18 : ((smallTab3.drop 18).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c19 : ((smallTab3.drop 19).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c20 : ((smallTab3.drop 20).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c21 : ((smallTab3.drop 21).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c22 : ((smallTab3.drop 22).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c23 : ((smallTab3.drop 23).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c24 : ((smallTab3.drop 24).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c25 : ((smallTab3.drop 25).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c26 : ((smallTab3.drop 26).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c27 : ((smallTab3.drop 27).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c28 : ((smallTab3.drop 28).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c29 : ((smallTab3.drop 29).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c30 : ((smallTab3.drop 30).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c31 : ((smallTab3.drop 31).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c32 : ((smallTab3.drop 32).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c33 : ((smallTab3.drop 33).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c34 : ((smallTab3.drop 34).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c35 : ((smallTab3.drop 35).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c36 : ((smallTab3.drop 36).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c37 : ((smallTab3.drop 37).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c38 : ((smallTab3.drop 38).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c39 : ((smallTab3.drop 39).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c40 : ((smallTab3.drop 40).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c41 : ((smallTab3.drop 41).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c42 : ((smallTab3.drop 42).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c43 : ((smallTab3.drop 43).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c44 : ((smallTab3.drop 44).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c45 : ((smallTab3.drop 45).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c46 : ((smallTab3.drop 46).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c47 : ((smallTab3.drop 47).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c48 : ((smallTab3.drop 48).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c49 : ((smallTab3.drop 49).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c50 : ((smallTab3.drop 50).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c51 : ((smallTab3.drop 51).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c52 : ((smallTab3.drop 52).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c53 : ((smallTab3.drop 53).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c54 : ((smallTab3.drop 54).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c55 : ((smallTab3.drop 55).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c56 : ((smallTab3.drop 56).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c57 : ((smallTab3.drop 57).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c58 : ((smallTab3.drop 58).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_c59 : ((smallTab3.drop 59).take 1).all smallOK = true := by decide +kernel

theorem smallTab3_ok : smallTab3.all smallOK = true := by
  have h60 : (smallTab3.drop 60).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h59 := list_all_chunk smallTab3 smallOK 59 1 smallTab3_c59 h60
  have h58 := list_all_chunk smallTab3 smallOK 58 1 smallTab3_c58 h59
  have h57 := list_all_chunk smallTab3 smallOK 57 1 smallTab3_c57 h58
  have h56 := list_all_chunk smallTab3 smallOK 56 1 smallTab3_c56 h57
  have h55 := list_all_chunk smallTab3 smallOK 55 1 smallTab3_c55 h56
  have h54 := list_all_chunk smallTab3 smallOK 54 1 smallTab3_c54 h55
  have h53 := list_all_chunk smallTab3 smallOK 53 1 smallTab3_c53 h54
  have h52 := list_all_chunk smallTab3 smallOK 52 1 smallTab3_c52 h53
  have h51 := list_all_chunk smallTab3 smallOK 51 1 smallTab3_c51 h52
  have h50 := list_all_chunk smallTab3 smallOK 50 1 smallTab3_c50 h51
  have h49 := list_all_chunk smallTab3 smallOK 49 1 smallTab3_c49 h50
  have h48 := list_all_chunk smallTab3 smallOK 48 1 smallTab3_c48 h49
  have h47 := list_all_chunk smallTab3 smallOK 47 1 smallTab3_c47 h48
  have h46 := list_all_chunk smallTab3 smallOK 46 1 smallTab3_c46 h47
  have h45 := list_all_chunk smallTab3 smallOK 45 1 smallTab3_c45 h46
  have h44 := list_all_chunk smallTab3 smallOK 44 1 smallTab3_c44 h45
  have h43 := list_all_chunk smallTab3 smallOK 43 1 smallTab3_c43 h44
  have h42 := list_all_chunk smallTab3 smallOK 42 1 smallTab3_c42 h43
  have h41 := list_all_chunk smallTab3 smallOK 41 1 smallTab3_c41 h42
  have h40 := list_all_chunk smallTab3 smallOK 40 1 smallTab3_c40 h41
  have h39 := list_all_chunk smallTab3 smallOK 39 1 smallTab3_c39 h40
  have h38 := list_all_chunk smallTab3 smallOK 38 1 smallTab3_c38 h39
  have h37 := list_all_chunk smallTab3 smallOK 37 1 smallTab3_c37 h38
  have h36 := list_all_chunk smallTab3 smallOK 36 1 smallTab3_c36 h37
  have h35 := list_all_chunk smallTab3 smallOK 35 1 smallTab3_c35 h36
  have h34 := list_all_chunk smallTab3 smallOK 34 1 smallTab3_c34 h35
  have h33 := list_all_chunk smallTab3 smallOK 33 1 smallTab3_c33 h34
  have h32 := list_all_chunk smallTab3 smallOK 32 1 smallTab3_c32 h33
  have h31 := list_all_chunk smallTab3 smallOK 31 1 smallTab3_c31 h32
  have h30 := list_all_chunk smallTab3 smallOK 30 1 smallTab3_c30 h31
  have h29 := list_all_chunk smallTab3 smallOK 29 1 smallTab3_c29 h30
  have h28 := list_all_chunk smallTab3 smallOK 28 1 smallTab3_c28 h29
  have h27 := list_all_chunk smallTab3 smallOK 27 1 smallTab3_c27 h28
  have h26 := list_all_chunk smallTab3 smallOK 26 1 smallTab3_c26 h27
  have h25 := list_all_chunk smallTab3 smallOK 25 1 smallTab3_c25 h26
  have h24 := list_all_chunk smallTab3 smallOK 24 1 smallTab3_c24 h25
  have h23 := list_all_chunk smallTab3 smallOK 23 1 smallTab3_c23 h24
  have h22 := list_all_chunk smallTab3 smallOK 22 1 smallTab3_c22 h23
  have h21 := list_all_chunk smallTab3 smallOK 21 1 smallTab3_c21 h22
  have h20 := list_all_chunk smallTab3 smallOK 20 1 smallTab3_c20 h21
  have h19 := list_all_chunk smallTab3 smallOK 19 1 smallTab3_c19 h20
  have h18 := list_all_chunk smallTab3 smallOK 18 1 smallTab3_c18 h19
  have h17 := list_all_chunk smallTab3 smallOK 17 1 smallTab3_c17 h18
  have h16 := list_all_chunk smallTab3 smallOK 16 1 smallTab3_c16 h17
  have h15 := list_all_chunk smallTab3 smallOK 15 1 smallTab3_c15 h16
  have h14 := list_all_chunk smallTab3 smallOK 14 1 smallTab3_c14 h15
  have h13 := list_all_chunk smallTab3 smallOK 13 1 smallTab3_c13 h14
  have h12 := list_all_chunk smallTab3 smallOK 12 1 smallTab3_c12 h13
  have h11 := list_all_chunk smallTab3 smallOK 11 1 smallTab3_c11 h12
  have h10 := list_all_chunk smallTab3 smallOK 10 1 smallTab3_c10 h11
  have h9 := list_all_chunk smallTab3 smallOK 9 1 smallTab3_c9 h10
  have h8 := list_all_chunk smallTab3 smallOK 8 1 smallTab3_c8 h9
  have h7 := list_all_chunk smallTab3 smallOK 7 1 smallTab3_c7 h8
  have h6 := list_all_chunk smallTab3 smallOK 6 1 smallTab3_c6 h7
  have h5 := list_all_chunk smallTab3 smallOK 5 1 smallTab3_c5 h6
  have h4 := list_all_chunk smallTab3 smallOK 4 1 smallTab3_c4 h5
  have h3 := list_all_chunk smallTab3 smallOK 3 1 smallTab3_c3 h4
  have h2 := list_all_chunk smallTab3 smallOK 2 1 smallTab3_c2 h3
  have h1 := list_all_chunk smallTab3 smallOK 1 1 smallTab3_c1 h2
  have h0 := list_all_chunk smallTab3 smallOK 0 1 smallTab3_c0 h1
  simpa using h0

end Q281L
