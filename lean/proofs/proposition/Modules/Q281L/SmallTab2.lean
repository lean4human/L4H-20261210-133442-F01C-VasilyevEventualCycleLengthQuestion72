import Q281L.Small
import Q281L.ListChunk

/-! Explicit plain cycles, part 2 of the table for lengths 169 to 725 (round5/gen_small.py from the T4516
witnesses), checked by `decide +kernel` one cycle at a time to keep the kernel's memory small. -/

namespace Q281L

def smallTab2 : List SmallW := [
  { l := 289, y := 8, m := 143, w := 5367250893380354987670995249710320589962717, j := 0, a0 := 182 },
  { l := 290, y := 37, m := 153, w := 1406994765342540942835981388941709646988082138, j := 0, a0 := 182 },
  { l := 291, y := 107, m := 70, w := 553815530487326638019, j := 0, a0 := 183 },
  { l := 292, y := 12, m := 147, w := 158456325028528675187087900398, j := 0, a0 := 184 },
  { l := 293, y := 25, m := 92, w := 2108082657953049320689167856, j := 0, a0 := 184 },
  { l := 294, y := 5, m := 60, w := 120957132112375771, j := 0, a0 := 185 },
  { l := 295, y := 23, m := 166, w := 649037107316853453566312041151869, j := 0, a0 := 186 },
  { l := 296, y := 36, m := 166, w := 41376799152088670421173100334092549572638703329023, j := 0, a0 := 186 },
  { l := 297, y := 11, m := 64, w := 3162471916008716127, j := 0, a0 := 187 },
  { l := 298, y := 23, m := 278, w := 217198601265681130529075344813167142367358480009783642404261051529095115560722597821, j := 1, a0 := 188 },
  { l := 299, y := 10, m := 176, w := 44952319297909912870812685917508871419577425982242423, j := 0, a0 := 188 },
  { l := 300, y := 12, m := 155, w := 21408715390589398532786939598799777419917000430, j := 0, a0 := 189 },
  { l := 301, y := 73, m := 118, w := 92725945008277812788242867660322740, j := 0, a0 := 189 },
  { l := 302, y := 20, m := 249, w := 353086832932799747792375429283388523422802694484377003010745060447651443711, j := 0, a0 := 190 },
  { l := 303, y := 10, m := 19, w := 65007, j := 0, a0 := 191 },
  { l := 304, y := 75, m := 177, w := 1285931939519136129761927734754492494327398553022509, j := 0, a0 := 191 },
  { l := 305, y := 47, m := 175, w := 18869078963659665468666001482585525214825877992374255, j := 0, a0 := 192 },
  { l := 306, y := 58, m := 156, w := 5070602400912917605986812820187, j := 0, a0 := 193 },
  { l := 307, y := 102, m := 167, w := 43564929869188314161639634505575338785683680526333, j := 0, a0 := 193 },
  { l := 308, y := 17, m := 194, w := 11228904502537933099448391762950257635810586360909596057339, j := 0, a0 := 194 },
  { l := 309, y := 103, m := 160, w := 312918818277029589488502650955421670872196962223, j := 0, a0 := 194 },
  { l := 310, y := 23, m := 185, w := 23015587480529875389192130228979401083825305029303074173, j := 0, a0 := 195 },
  { l := 311, y := 34, m := 170, w := 584133165499523680993757069261793146680343407673335, j := 0, a0 := 196 },
  { l := 312, y := 22, m := 272, w := 3242753355933293237700197946301011192968304750965413698718580912181558403233448303, j := 0, a0 := 196 },
  { l := 313, y := 11, m := 177, w := 75295182581539808395436359852484509192054214745079799, j := 0, a0 := 197 },
  { l := 314, y := 51, m := 81, w := 4611686018152606159, j := 0, a0 := 198 },
  { l := 315, y := 41, m := 89, w := 304327018253095532022986875, j := 0, a0 := 198 },
  { l := 316, y := 20, m := 173, w := 4705948911346238024714772490780281824503388421567487, j := 0, a0 := 199 },
  { l := 317, y := 83, m := 266, w := 31089984201825229272721971888639183455457720347791322480897668118198396165508087, j := 1, a0 := 200 },
  { l := 318, y := 17, m := 153, w := 5358320263805538690971240627482704110877927271, j := 0, a0 := 200 },
  { l := 319, y := 26, m := 193, w := 5614452251268966549724195881475128817905293180454798028669, j := 0, a0 := 201 },
  { l := 320, y := 25, m := 190, w := 616818135707974110375414659911553099301308127191693716976, j := 0, a0 := 201 },
  { l := 321, y := 11, m := 207, w := 44590539517088750113493927080735218639480177670379828606615543, j := 0, a0 := 202 },
  { l := 322, y := 95, m := 93, w := 3432696457727603397199738751, j := 0, a0 := 203 },
  { l := 323, y := 36, m := 181, w := 1206002375846021293432028120185840458784704688405061375, j := 0, a0 := 203 },
  { l := 324, y := 20, m := 199, w := 376501653429561468780427304034207261184206613724550034961407, j := 0, a0 := 204 },
  { l := 325, y := 34, m := 94, w := 9903520332729786272902536095, j := 0, a0 := 205 },
  { l := 326, y := 22, m := 90, w := 152546678126011541142077807, j := 0, a0 := 205 },
  { l := 327, y := 11, m := 202, w := 775710017251477557859191514310820485203903826057503333662199, j := 0, a0 := 206 },
  { l := 328, y := 25, m := 204, w := 9399007391443415747763511128557590094608552997350967368150512, j := 0, a0 := 206 },
  { l := 329, y := 14, m := 154, w := 245308197183836874363933529565216374951772125, j := 0, a0 := 207 },
  { l := 330, y := 17, m := 108, w := 59226133007682610383725467131643, j := 0, a0 := 208 },
  { l := 331, y := 23, m := 136, w := 40876328762720060805322210801396844824509, j := 0, a0 := 208 },
  { l := 332, y := 95, m := 184, w := 9660968429393748719956992759083788909990849532095618859, j := 0, a0 := 209 },
  { l := 333, y := 28, m := 107, w := 125296503251448117255897956709887, j := 0, a0 := 210 },
  { l := 334, y := 24, m := 103, w := 3779389688093236532213534685135, j := 0, a0 := 210 },
  { l := 335, y := 10, m := 188, w := 22258594827632748590197318104532135772079590890213875439, j := 0, a0 := 211 },
  { l := 336, y := 37, m := 196, w := 18329600355562942029248867020909123380318828912437469150170, j := 0, a0 := 211 },
  { l := 337, y := 27, m := 133, w := 5110092414670581608768056847564004766695, j := 0, a0 := 212 },
  { l := 338, y := 8, m := 103, w := 4119864455464112037733902835133, j := 0, a0 := 213 },
  { l := 339, y := 55, m := 103, w := 612703929652020194837101713391, j := 0, a0 := 213 },
  { l := 340, y := 42, m := 190, w := 725201876025493203424367439199673669901158524866636250287, j := 0, a0 := 214 },
  { l := 341, y := 21, m := 26, w := 64641917, j := 0, a0 := 215 },
  { l := 342, y := 25, m := 228, w := 168242740556981429854078031721548749870849705282520268296071147351792, j := 0, a0 := 215 },
  { l := 343, y := 5, m := 116, w := 15161890049966748258233719585700795, j := 0, a0 := 216 },
  { l := 344, y := 34, m := 132, w := 1361129467683763525260055346760470495231, j := 0, a0 := 217 },
  { l := 345, y := 58, m := 229, w := 423973248778138939279319153860490594379060727424927252325827384180735, j := 0, a0 := 217 },
  { l := 346, y := 5, m := 32, w := 4137082743, j := 0, a0 := 218 },
  { l := 347, y := 25, m := 202, w := 2971255214407454645595662759192939684519741022219796026945008, j := 0, a0 := 218 },
  { l := 348, y := 21, m := 191, w := 41377379603378999260745961463292963823549608134811425533, j := 0, a0 := 219 }
]

theorem smallTab2_c0 : ((smallTab2.drop 0).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c1 : ((smallTab2.drop 1).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c2 : ((smallTab2.drop 2).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c3 : ((smallTab2.drop 3).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c4 : ((smallTab2.drop 4).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c5 : ((smallTab2.drop 5).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c6 : ((smallTab2.drop 6).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c7 : ((smallTab2.drop 7).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c8 : ((smallTab2.drop 8).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c9 : ((smallTab2.drop 9).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c10 : ((smallTab2.drop 10).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c11 : ((smallTab2.drop 11).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c12 : ((smallTab2.drop 12).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c13 : ((smallTab2.drop 13).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c14 : ((smallTab2.drop 14).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c15 : ((smallTab2.drop 15).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c16 : ((smallTab2.drop 16).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c17 : ((smallTab2.drop 17).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c18 : ((smallTab2.drop 18).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c19 : ((smallTab2.drop 19).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c20 : ((smallTab2.drop 20).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c21 : ((smallTab2.drop 21).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c22 : ((smallTab2.drop 22).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c23 : ((smallTab2.drop 23).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c24 : ((smallTab2.drop 24).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c25 : ((smallTab2.drop 25).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c26 : ((smallTab2.drop 26).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c27 : ((smallTab2.drop 27).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c28 : ((smallTab2.drop 28).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c29 : ((smallTab2.drop 29).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c30 : ((smallTab2.drop 30).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c31 : ((smallTab2.drop 31).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c32 : ((smallTab2.drop 32).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c33 : ((smallTab2.drop 33).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c34 : ((smallTab2.drop 34).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c35 : ((smallTab2.drop 35).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c36 : ((smallTab2.drop 36).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c37 : ((smallTab2.drop 37).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c38 : ((smallTab2.drop 38).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c39 : ((smallTab2.drop 39).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c40 : ((smallTab2.drop 40).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c41 : ((smallTab2.drop 41).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c42 : ((smallTab2.drop 42).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c43 : ((smallTab2.drop 43).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c44 : ((smallTab2.drop 44).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c45 : ((smallTab2.drop 45).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c46 : ((smallTab2.drop 46).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c47 : ((smallTab2.drop 47).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c48 : ((smallTab2.drop 48).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c49 : ((smallTab2.drop 49).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c50 : ((smallTab2.drop 50).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c51 : ((smallTab2.drop 51).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c52 : ((smallTab2.drop 52).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c53 : ((smallTab2.drop 53).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c54 : ((smallTab2.drop 54).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c55 : ((smallTab2.drop 55).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c56 : ((smallTab2.drop 56).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c57 : ((smallTab2.drop 57).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c58 : ((smallTab2.drop 58).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_c59 : ((smallTab2.drop 59).take 1).all smallOK = true := by decide +kernel

theorem smallTab2_ok : smallTab2.all smallOK = true := by
  have h60 : (smallTab2.drop 60).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h59 := list_all_chunk smallTab2 smallOK 59 1 smallTab2_c59 h60
  have h58 := list_all_chunk smallTab2 smallOK 58 1 smallTab2_c58 h59
  have h57 := list_all_chunk smallTab2 smallOK 57 1 smallTab2_c57 h58
  have h56 := list_all_chunk smallTab2 smallOK 56 1 smallTab2_c56 h57
  have h55 := list_all_chunk smallTab2 smallOK 55 1 smallTab2_c55 h56
  have h54 := list_all_chunk smallTab2 smallOK 54 1 smallTab2_c54 h55
  have h53 := list_all_chunk smallTab2 smallOK 53 1 smallTab2_c53 h54
  have h52 := list_all_chunk smallTab2 smallOK 52 1 smallTab2_c52 h53
  have h51 := list_all_chunk smallTab2 smallOK 51 1 smallTab2_c51 h52
  have h50 := list_all_chunk smallTab2 smallOK 50 1 smallTab2_c50 h51
  have h49 := list_all_chunk smallTab2 smallOK 49 1 smallTab2_c49 h50
  have h48 := list_all_chunk smallTab2 smallOK 48 1 smallTab2_c48 h49
  have h47 := list_all_chunk smallTab2 smallOK 47 1 smallTab2_c47 h48
  have h46 := list_all_chunk smallTab2 smallOK 46 1 smallTab2_c46 h47
  have h45 := list_all_chunk smallTab2 smallOK 45 1 smallTab2_c45 h46
  have h44 := list_all_chunk smallTab2 smallOK 44 1 smallTab2_c44 h45
  have h43 := list_all_chunk smallTab2 smallOK 43 1 smallTab2_c43 h44
  have h42 := list_all_chunk smallTab2 smallOK 42 1 smallTab2_c42 h43
  have h41 := list_all_chunk smallTab2 smallOK 41 1 smallTab2_c41 h42
  have h40 := list_all_chunk smallTab2 smallOK 40 1 smallTab2_c40 h41
  have h39 := list_all_chunk smallTab2 smallOK 39 1 smallTab2_c39 h40
  have h38 := list_all_chunk smallTab2 smallOK 38 1 smallTab2_c38 h39
  have h37 := list_all_chunk smallTab2 smallOK 37 1 smallTab2_c37 h38
  have h36 := list_all_chunk smallTab2 smallOK 36 1 smallTab2_c36 h37
  have h35 := list_all_chunk smallTab2 smallOK 35 1 smallTab2_c35 h36
  have h34 := list_all_chunk smallTab2 smallOK 34 1 smallTab2_c34 h35
  have h33 := list_all_chunk smallTab2 smallOK 33 1 smallTab2_c33 h34
  have h32 := list_all_chunk smallTab2 smallOK 32 1 smallTab2_c32 h33
  have h31 := list_all_chunk smallTab2 smallOK 31 1 smallTab2_c31 h32
  have h30 := list_all_chunk smallTab2 smallOK 30 1 smallTab2_c30 h31
  have h29 := list_all_chunk smallTab2 smallOK 29 1 smallTab2_c29 h30
  have h28 := list_all_chunk smallTab2 smallOK 28 1 smallTab2_c28 h29
  have h27 := list_all_chunk smallTab2 smallOK 27 1 smallTab2_c27 h28
  have h26 := list_all_chunk smallTab2 smallOK 26 1 smallTab2_c26 h27
  have h25 := list_all_chunk smallTab2 smallOK 25 1 smallTab2_c25 h26
  have h24 := list_all_chunk smallTab2 smallOK 24 1 smallTab2_c24 h25
  have h23 := list_all_chunk smallTab2 smallOK 23 1 smallTab2_c23 h24
  have h22 := list_all_chunk smallTab2 smallOK 22 1 smallTab2_c22 h23
  have h21 := list_all_chunk smallTab2 smallOK 21 1 smallTab2_c21 h22
  have h20 := list_all_chunk smallTab2 smallOK 20 1 smallTab2_c20 h21
  have h19 := list_all_chunk smallTab2 smallOK 19 1 smallTab2_c19 h20
  have h18 := list_all_chunk smallTab2 smallOK 18 1 smallTab2_c18 h19
  have h17 := list_all_chunk smallTab2 smallOK 17 1 smallTab2_c17 h18
  have h16 := list_all_chunk smallTab2 smallOK 16 1 smallTab2_c16 h17
  have h15 := list_all_chunk smallTab2 smallOK 15 1 smallTab2_c15 h16
  have h14 := list_all_chunk smallTab2 smallOK 14 1 smallTab2_c14 h15
  have h13 := list_all_chunk smallTab2 smallOK 13 1 smallTab2_c13 h14
  have h12 := list_all_chunk smallTab2 smallOK 12 1 smallTab2_c12 h13
  have h11 := list_all_chunk smallTab2 smallOK 11 1 smallTab2_c11 h12
  have h10 := list_all_chunk smallTab2 smallOK 10 1 smallTab2_c10 h11
  have h9 := list_all_chunk smallTab2 smallOK 9 1 smallTab2_c9 h10
  have h8 := list_all_chunk smallTab2 smallOK 8 1 smallTab2_c8 h9
  have h7 := list_all_chunk smallTab2 smallOK 7 1 smallTab2_c7 h8
  have h6 := list_all_chunk smallTab2 smallOK 6 1 smallTab2_c6 h7
  have h5 := list_all_chunk smallTab2 smallOK 5 1 smallTab2_c5 h6
  have h4 := list_all_chunk smallTab2 smallOK 4 1 smallTab2_c4 h5
  have h3 := list_all_chunk smallTab2 smallOK 3 1 smallTab2_c3 h4
  have h2 := list_all_chunk smallTab2 smallOK 2 1 smallTab2_c2 h3
  have h1 := list_all_chunk smallTab2 smallOK 1 1 smallTab2_c1 h2
  have h0 := list_all_chunk smallTab2 smallOK 0 1 smallTab2_c0 h1
  simpa using h0

end Q281L
