import Q281L.Small
import Q281L.ListChunk

/-! Explicit plain cycles, part 1 of the table for lengths 169 to 725 (round5/gen_small.py from the T4516
witnesses), checked by `decide +kernel` one cycle at a time to keep the kernel's memory small. -/

namespace Q281L

def smallTab1 : List SmallW := [
  { l := 229, y := 5, m := 113, w := 19807040627385905792948332475, j := 0, a0 := 144 },
  { l := 230, y := 51, m := 81, w := 4611686018152606159, j := 0, a0 := 145 },
  { l := 231, y := 62, m := 106, w := 9423042257539619855229420305469, j := 0, a0 := 145 },
  { l := 232, y := 5, m := 103, w := 788871237124616333149249403835, j := 0, a0 := 146 },
  { l := 233, y := 37, m := 199, w := 118763228121749834250621497792231786037956516023862021356506, j := 1, a0 := 147 },
  { l := 234, y := 25, m := 109, w := 50487759175975445321551961845488, j := 0, a0 := 147 },
  { l := 235, y := 14, m := 102, w := 2243040776559545713030144653277, j := 0, a0 := 148 },
  { l := 236, y := 25, m := 190, w := 616818135707974110375414659911553099301308127191693716976, j := 0, a0 := 148 },
  { l := 237, y := 13, m := 37, w := 132386647796, j := 0, a0 := 149 },
  { l := 238, y := 51, m := 88, w := 50774889035500443490265551, j := 0, a0 := 150 },
  { l := 239, y := 36, m := 181, w := 1206002375846021293432028120185840458784704688405061375, j := 0, a0 := 150 },
  { l := 240, y := 5, m := 131, w := 634804606627083853301882592944717757371, j := 0, a0 := 151 },
  { l := 241, y := 41, m := 16, w := 9207, j := 0, a0 := 152 },
  { l := 242, y := 36, m := 96, w := 22107588054723218152104107775, j := 0, a0 := 152 },
  { l := 243, y := 37, m := 128, w := 49161799658055374491835365160081980348, j := 0, a0 := 153 },
  { l := 244, y := 25, m := 212, w := 3274697113325711655649030482765799998419725036363986008700546544, j := 0, a0 := 153 },
  { l := 245, y := 77, m := 130, w := 332109691665759387280978277833117724723, j := 0, a0 := 154 },
  { l := 246, y := 17, m := 108, w := 59226133007682610383725467131643, j := 0, a0 := 155 },
  { l := 247, y := 25, m := 78, w := 18260000039697295273456, j := 0, a0 := 155 },
  { l := 248, y := 5, m := 120, w := 218076487865503387784186638775576507, j := 0, a0 := 156 },
  { l := 249, y := 36, m := 110, w := 649037108525779273180940605548239, j := 0, a0 := 157 },
  { l := 250, y := 24, m := 103, w := 3779389688093236532213534685135, j := 0, a0 := 157 },
  { l := 251, y := 21, m := 133, w := 1105917692651506331284496069345723497934, j := 0, a0 := 158 },
  { l := 252, y := 55, m := 227, w := 99698781046480357198723765548271869524319102787684634839996439631855, j := 0, a0 := 158 },
  { l := 253, y := 27, m := 133, w := 5110092414670581608768056847564004766695, j := 0, a0 := 159 },
  { l := 254, y := 8, m := 103, w := 4119864455464112037733902835133, j := 0, a0 := 160 },
  { l := 255, y := 25, m := 147, w := 21932197113710656507926323639881661350342128, j := 0, a0 := 160 },
  { l := 256, y := 13, m := 109, w := 263671325149703170414969781448568, j := 0, a0 := 161 },
  { l := 257, y := 24, m := 112, w := 850886944542471010273512652691421, j := 0, a0 := 162 },
  { l := 258, y := 34, m := 121, w := 990744330395513397500584836500181919, j := 0, a0 := 162 },
  { l := 259, y := 5, m := 116, w := 15161890049966748258233719585700795, j := 0, a0 := 163 },
  { l := 260, y := 45, m := 136, w := 77371252455336267181195263, j := 0, a0 := 164 },
  { l := 261, y := 49, m := 123, w := 1940721926395743777053916106969701856, j := 0, a0 := 164 },
  { l := 262, y := 5, m := 32, w := 4137082743, j := 0, a0 := 165 },
  { l := 263, y := 25, m := 202, w := 2971255214407454645595662759192939684519741022219796026945008, j := 0, a0 := 165 },
  { l := 264, y := 77, m := 118, w := 134999718476648023252464528101666867, j := 0, a0 := 166 },
  { l := 265, y := 47, m := 128, w := 134774492857685131466449532222814502671, j := 0, a0 := 167 },
  { l := 266, y := 50, m := 240, w := 748707932457068615679024515020027403369181510433007486663190752928850011, j := 0, a0 := 167 },
  { l := 267, y := 11, m := 168, w := 92154331040867836347553100235450132638549813706743, j := 0, a0 := 168 },
  { l := 268, y := 45, m := 144, w := 10453474311811229752337372850976453818318847, j := 0, a0 := 169 },
  { l := 269, y := 54, m := 122, w := 488237818506165723617348138061254527, j := 0, a0 := 169 },
  { l := 270, y := 19, m := 144, w := 8152339386408212266111043075229166966947294, j := 0, a0 := 170 },
  { l := 271, y := 109, m := 221, w := 567955422724745911778294829773962830564265459132547631853753675742, j := 0, a0 := 170 },
  { l := 272, y := 50, m := 31, w := 1870257104, j := 0, a0 := 171 },
  { l := 273, y := 9, m := 120, w := 503652795278482742877265458521662959, j := 0, a0 := 172 },
  { l := 274, y := 73, m := 88, w := 144473405448342827204409268, j := 0, a0 := 172 },
  { l := 275, y := 13, m := 126, w := 2658455991879316755628959189265276664, j := 0, a0 := 173 },
  { l := 276, y := 15, m := 18, w := 32503, j := 0, a0 := 174 },
  { l := 277, y := 16, m := 125, w := 13041333262602552797355635689710940063, j := 0, a0 := 174 },
  { l := 278, y := 3, m := 125, w := 16116889448911447772072494672693214703, j := 0, a0 := 175 },
  { l := 279, y := 96, m := 144, w := 1237940039285380274899124223, j := 0, a0 := 176 },
  { l := 280, y := 44, m := 45, w := 16301511601923, j := 0, a0 := 176 },
  { l := 281, y := 11, m := 137, w := 83863295209068046682359300776723759218167, j := 0, a0 := 177 },
  { l := 282, y := 103, m := 153, w := 4633316652542255179912881554330721413523691439, j := 0, a0 := 177 },
  { l := 283, y := 34, m := 166, w := 45203410873756900593296396648182605471246039646207, j := 0, a0 := 178 },
  { l := 284, y := 21, m := 143, w := 9903520314283042199192993774, j := 0, a0 := 179 },
  { l := 285, y := 23, m := 113, w := 2897685781508681649632589614385085, j := 0, a0 := 179 },
  { l := 286, y := 5, m := 144, w := 10734501786760709975341990499420641179925435, j := 0, a0 := 180 },
  { l := 287, y := 45, m := 139, w := 154742504910672534362390527, j := 0, a0 := 181 },
  { l := 288, y := 25, m := 150, w := 687008114352685438421887391962921035515227888, j := 0, a0 := 181 }
]

theorem smallTab1_c0 : ((smallTab1.drop 0).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c1 : ((smallTab1.drop 1).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c2 : ((smallTab1.drop 2).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c3 : ((smallTab1.drop 3).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c4 : ((smallTab1.drop 4).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c5 : ((smallTab1.drop 5).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c6 : ((smallTab1.drop 6).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c7 : ((smallTab1.drop 7).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c8 : ((smallTab1.drop 8).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c9 : ((smallTab1.drop 9).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c10 : ((smallTab1.drop 10).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c11 : ((smallTab1.drop 11).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c12 : ((smallTab1.drop 12).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c13 : ((smallTab1.drop 13).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c14 : ((smallTab1.drop 14).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c15 : ((smallTab1.drop 15).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c16 : ((smallTab1.drop 16).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c17 : ((smallTab1.drop 17).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c18 : ((smallTab1.drop 18).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c19 : ((smallTab1.drop 19).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c20 : ((smallTab1.drop 20).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c21 : ((smallTab1.drop 21).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c22 : ((smallTab1.drop 22).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c23 : ((smallTab1.drop 23).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c24 : ((smallTab1.drop 24).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c25 : ((smallTab1.drop 25).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c26 : ((smallTab1.drop 26).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c27 : ((smallTab1.drop 27).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c28 : ((smallTab1.drop 28).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c29 : ((smallTab1.drop 29).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c30 : ((smallTab1.drop 30).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c31 : ((smallTab1.drop 31).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c32 : ((smallTab1.drop 32).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c33 : ((smallTab1.drop 33).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c34 : ((smallTab1.drop 34).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c35 : ((smallTab1.drop 35).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c36 : ((smallTab1.drop 36).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c37 : ((smallTab1.drop 37).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c38 : ((smallTab1.drop 38).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c39 : ((smallTab1.drop 39).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c40 : ((smallTab1.drop 40).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c41 : ((smallTab1.drop 41).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c42 : ((smallTab1.drop 42).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c43 : ((smallTab1.drop 43).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c44 : ((smallTab1.drop 44).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c45 : ((smallTab1.drop 45).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c46 : ((smallTab1.drop 46).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c47 : ((smallTab1.drop 47).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c48 : ((smallTab1.drop 48).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c49 : ((smallTab1.drop 49).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c50 : ((smallTab1.drop 50).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c51 : ((smallTab1.drop 51).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c52 : ((smallTab1.drop 52).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c53 : ((smallTab1.drop 53).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c54 : ((smallTab1.drop 54).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c55 : ((smallTab1.drop 55).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c56 : ((smallTab1.drop 56).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c57 : ((smallTab1.drop 57).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c58 : ((smallTab1.drop 58).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_c59 : ((smallTab1.drop 59).take 1).all smallOK = true := by decide +kernel

theorem smallTab1_ok : smallTab1.all smallOK = true := by
  have h60 : (smallTab1.drop 60).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h59 := list_all_chunk smallTab1 smallOK 59 1 smallTab1_c59 h60
  have h58 := list_all_chunk smallTab1 smallOK 58 1 smallTab1_c58 h59
  have h57 := list_all_chunk smallTab1 smallOK 57 1 smallTab1_c57 h58
  have h56 := list_all_chunk smallTab1 smallOK 56 1 smallTab1_c56 h57
  have h55 := list_all_chunk smallTab1 smallOK 55 1 smallTab1_c55 h56
  have h54 := list_all_chunk smallTab1 smallOK 54 1 smallTab1_c54 h55
  have h53 := list_all_chunk smallTab1 smallOK 53 1 smallTab1_c53 h54
  have h52 := list_all_chunk smallTab1 smallOK 52 1 smallTab1_c52 h53
  have h51 := list_all_chunk smallTab1 smallOK 51 1 smallTab1_c51 h52
  have h50 := list_all_chunk smallTab1 smallOK 50 1 smallTab1_c50 h51
  have h49 := list_all_chunk smallTab1 smallOK 49 1 smallTab1_c49 h50
  have h48 := list_all_chunk smallTab1 smallOK 48 1 smallTab1_c48 h49
  have h47 := list_all_chunk smallTab1 smallOK 47 1 smallTab1_c47 h48
  have h46 := list_all_chunk smallTab1 smallOK 46 1 smallTab1_c46 h47
  have h45 := list_all_chunk smallTab1 smallOK 45 1 smallTab1_c45 h46
  have h44 := list_all_chunk smallTab1 smallOK 44 1 smallTab1_c44 h45
  have h43 := list_all_chunk smallTab1 smallOK 43 1 smallTab1_c43 h44
  have h42 := list_all_chunk smallTab1 smallOK 42 1 smallTab1_c42 h43
  have h41 := list_all_chunk smallTab1 smallOK 41 1 smallTab1_c41 h42
  have h40 := list_all_chunk smallTab1 smallOK 40 1 smallTab1_c40 h41
  have h39 := list_all_chunk smallTab1 smallOK 39 1 smallTab1_c39 h40
  have h38 := list_all_chunk smallTab1 smallOK 38 1 smallTab1_c38 h39
  have h37 := list_all_chunk smallTab1 smallOK 37 1 smallTab1_c37 h38
  have h36 := list_all_chunk smallTab1 smallOK 36 1 smallTab1_c36 h37
  have h35 := list_all_chunk smallTab1 smallOK 35 1 smallTab1_c35 h36
  have h34 := list_all_chunk smallTab1 smallOK 34 1 smallTab1_c34 h35
  have h33 := list_all_chunk smallTab1 smallOK 33 1 smallTab1_c33 h34
  have h32 := list_all_chunk smallTab1 smallOK 32 1 smallTab1_c32 h33
  have h31 := list_all_chunk smallTab1 smallOK 31 1 smallTab1_c31 h32
  have h30 := list_all_chunk smallTab1 smallOK 30 1 smallTab1_c30 h31
  have h29 := list_all_chunk smallTab1 smallOK 29 1 smallTab1_c29 h30
  have h28 := list_all_chunk smallTab1 smallOK 28 1 smallTab1_c28 h29
  have h27 := list_all_chunk smallTab1 smallOK 27 1 smallTab1_c27 h28
  have h26 := list_all_chunk smallTab1 smallOK 26 1 smallTab1_c26 h27
  have h25 := list_all_chunk smallTab1 smallOK 25 1 smallTab1_c25 h26
  have h24 := list_all_chunk smallTab1 smallOK 24 1 smallTab1_c24 h25
  have h23 := list_all_chunk smallTab1 smallOK 23 1 smallTab1_c23 h24
  have h22 := list_all_chunk smallTab1 smallOK 22 1 smallTab1_c22 h23
  have h21 := list_all_chunk smallTab1 smallOK 21 1 smallTab1_c21 h22
  have h20 := list_all_chunk smallTab1 smallOK 20 1 smallTab1_c20 h21
  have h19 := list_all_chunk smallTab1 smallOK 19 1 smallTab1_c19 h20
  have h18 := list_all_chunk smallTab1 smallOK 18 1 smallTab1_c18 h19
  have h17 := list_all_chunk smallTab1 smallOK 17 1 smallTab1_c17 h18
  have h16 := list_all_chunk smallTab1 smallOK 16 1 smallTab1_c16 h17
  have h15 := list_all_chunk smallTab1 smallOK 15 1 smallTab1_c15 h16
  have h14 := list_all_chunk smallTab1 smallOK 14 1 smallTab1_c14 h15
  have h13 := list_all_chunk smallTab1 smallOK 13 1 smallTab1_c13 h14
  have h12 := list_all_chunk smallTab1 smallOK 12 1 smallTab1_c12 h13
  have h11 := list_all_chunk smallTab1 smallOK 11 1 smallTab1_c11 h12
  have h10 := list_all_chunk smallTab1 smallOK 10 1 smallTab1_c10 h11
  have h9 := list_all_chunk smallTab1 smallOK 9 1 smallTab1_c9 h10
  have h8 := list_all_chunk smallTab1 smallOK 8 1 smallTab1_c8 h9
  have h7 := list_all_chunk smallTab1 smallOK 7 1 smallTab1_c7 h8
  have h6 := list_all_chunk smallTab1 smallOK 6 1 smallTab1_c6 h7
  have h5 := list_all_chunk smallTab1 smallOK 5 1 smallTab1_c5 h6
  have h4 := list_all_chunk smallTab1 smallOK 4 1 smallTab1_c4 h5
  have h3 := list_all_chunk smallTab1 smallOK 3 1 smallTab1_c3 h4
  have h2 := list_all_chunk smallTab1 smallOK 2 1 smallTab1_c2 h3
  have h1 := list_all_chunk smallTab1 smallOK 1 1 smallTab1_c1 h2
  have h0 := list_all_chunk smallTab1 smallOK 0 1 smallTab1_c0 h1
  simpa using h0

end Q281L
