import Q281L.Small
import Q281L.ListChunk

/-! Explicit plain cycles, part 0 of the table for lengths 169 to 725 (round5/gen_small.py from the T4516
witnesses), checked by `decide +kernel` one cycle at a time to keep the kernel's memory small. -/

namespace Q281L

def smallTab0 : List SmallW := [
  { l := 169, y := 27, m := 133, w := 5110092414670581608768056847564004766695, j := 0, a0 := 106 },
  { l := 170, y := 11, m := 115, w := 16344379948936701559925251963076087, j := 0, a0 := 107 },
  { l := 171, y := 7, m := 155, w := 5580669348911083449510911149072060791832689532, j := 0, a0 := 107 },
  { l := 172, y := 52, m := 113, w := 178738734634541528852469973372851, j := 0, a0 := 108 },
  { l := 173, y := 24, m := 112, w := 850886944542471010273512652691421, j := 0, a0 := 109 },
  { l := 174, y := 7, m := 68, w := 137781432234031430524, j := 0, a0 := 109 },
  { l := 175, y := 5, m := 122, w := 2092080633463897799670432251273739195, j := 0, a0 := 110 },
  { l := 176, y := 63, m := 30, w := 414952958, j := 0, a0 := 111 },
  { l := 177, y := 65, m := 125, w := 7762887705582975108215664427878807425, j := 0, a0 := 111 },
  { l := 178, y := 14, m := 117, w := 65377519795746806239701007852304349, j := 0, a0 := 112 },
  { l := 179, y := 55, m := 125, w := 19178387955604830525615937367491647471, j := 0, a0 := 112 },
  { l := 180, y := 25, m := 35, w := 10334694896, j := 0, a0 := 113 },
  { l := 181, y := 15, m := 22, w := 1785467, j := 0, a0 := 114 },
  { l := 182, y := 4, m := 75, w := 2282500004962161909182, j := 0, a0 := 114 },
  { l := 183, y := 61, m := 129, w := 11713821712854646687828525633043955693, j := 0, a0 := 115 },
  { l := 184, y := 36, m := 42, w := 11758706431, j := 0, a0 := 116 },
  { l := 185, y := 36, m := 123, w := 976475637012331447234696276122509055, j := 0, a0 := 116 },
  { l := 186, y := 19, m := 160, w := 316834839374910971184064060542590501082430717406, j := 0, a0 := 117 },
  { l := 187, y := 167, m := 179, w := 94421820356084493547211649337020296627211213821407037, j := 0, a0 := 117 },
  { l := 188, y := 75, m := 51, w := 628335443898413, j := 0, a0 := 118 },
  { l := 189, y := 53, m := 137, w := 80536033961736140022722297095846143451630, j := 0, a0 := 119 },
  { l := 190, y := 23, m := 149, w := 87937172833908808927248836808856852936755133, j := 0, a0 := 119 },
  { l := 191, y := 61, m := 161, w := 1272748129970539723953533553885153372267700289203, j := 0, a0 := 120 },
  { l := 192, y := 33, m := 74, w := 4492196421158056190955, j := 0, a0 := 121 },
  { l := 193, y := 25, m := 70, w := 551125728936125722096, j := 0, a0 := 121 },
  { l := 194, y := 8, m := 46, w := 31814807574509, j := 0, a0 := 122 },
  { l := 195, y := 66, m := 86, w := 144115188075855799, j := 0, a0 := 123 },
  { l := 196, y := 11, m := 44, w := 8387821551079, j := 0, a0 := 123 },
  { l := 197, y := 11, m := 144, w := 11060011322610859124156970638095839187942903, j := 0, a0 := 124 },
  { l := 198, y := 126, m := 145, w := 20290993652818294575421709914165640937462735, j := 0, a0 := 124 },
  { l := 199, y := 76, m := 50, w := 483070807240758, j := 0, a0 := 125 },
  { l := 200, y := 14, m := 144, w := 19807040628566084398385987549, j := 0, a0 := 126 },
  { l := 201, y := 29, m := 85, w := 18059175681042853400551158, j := 0, a0 := 126 },
  { l := 202, y := 5, m := 151, w := 1415681449294189967892092241676267416056691643, j := 0, a0 := 127 },
  { l := 203, y := 58, m := 58, w := 67212552110243199, j := 0, a0 := 128 },
  { l := 204, y := 25, m := 157, w := 90603612754828157945093903467281114627628265200, j := 0, a0 := 128 },
  { l := 205, y := 11, m := 53, w := 944977594627935, j := 0, a0 := 129 },
  { l := 206, y := 37, m := 153, w := 1406994765342540942835981388941709646988082138, j := 0, a0 := 129 },
  { l := 207, y := 14, m := 154, w := 245308197183836874363933529565216374951772125, j := 0, a0 := 130 },
  { l := 208, y := 14, m := 152, w := 2676089423823674816598367449849972177489625053, j := 0, a0 := 131 },
  { l := 209, y := 25, m := 92, w := 2108082657953049320689167856, j := 0, a0 := 131 },
  { l := 210, y := 5, m := 175, w := 17947318593480343251564794785290547430379632352754619, j := 0, a0 := 132 },
  { l := 211, y := 33, m := 63, w := 414239209780372459, j := 0, a0 := 133 },
  { l := 212, y := 36, m := 168, w := 134912903941266457186208929627934662830618386079487, j := 0, a0 := 133 },
  { l := 213, y := 11, m := 64, w := 3162471916008716127, j := 0, a0 := 134 },
  { l := 214, y := 81, m := 0, w := 0, j := 0, a0 := 135 },
  { l := 215, y := 36, m := 66, w := 34445144044957835007, j := 0, a0 := 135 },
  { l := 216, y := 19, m := 62, w := 12329897355394541, j := 0, a0 := 136 },
  { l := 217, y := 49, m := 191, w := 1233636271415948220750829319823106198602616254383387433952, j := 0, a0 := 136 },
  { l := 218, y := 38, m := 74, w := 3238371241992925314776, j := 0, a0 := 137 },
  { l := 219, y := 17, m := 84, w := 6020984918415930911743739, j := 0, a0 := 138 },
  { l := 220, y := 50, m := 178, w := 2571863879038272259523855469508984988654797106045019, j := 0, a0 := 138 },
  { l := 221, y := 11, m := 79, w := 257334308832159340904439, j := 0, a0 := 139 },
  { l := 222, y := 63, m := 87, w := 64771309320200598861766015, j := 0, a0 := 140 },
  { l := 223, y := 71, m := 75, w := 17635913751018411523975, j := 0, a0 := 140 },
  { l := 224, y := 17, m := 201, w := 387855008625738778929595757155410242601951913028751666831099, j := 0, a0 := 141 },
  { l := 225, y := 195, m := 171, w := 1404499961731414441295922545075339197110845638043577, j := 0, a0 := 141 },
  { l := 226, y := 21, m := 153, w := 122654098591918437181966764782608187475886062, j := 0, a0 := 142 },
  { l := 227, y := 34, m := 170, w := 584133165499523680993757069261793146680343407673335, j := 0, a0 := 143 },
  { l := 228, y := 19, m := 90, w := 577717118549439577069469165, j := 0, a0 := 143 }
]

theorem smallTab0_c0 : ((smallTab0.drop 0).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c1 : ((smallTab0.drop 1).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c2 : ((smallTab0.drop 2).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c3 : ((smallTab0.drop 3).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c4 : ((smallTab0.drop 4).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c5 : ((smallTab0.drop 5).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c6 : ((smallTab0.drop 6).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c7 : ((smallTab0.drop 7).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c8 : ((smallTab0.drop 8).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c9 : ((smallTab0.drop 9).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c10 : ((smallTab0.drop 10).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c11 : ((smallTab0.drop 11).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c12 : ((smallTab0.drop 12).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c13 : ((smallTab0.drop 13).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c14 : ((smallTab0.drop 14).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c15 : ((smallTab0.drop 15).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c16 : ((smallTab0.drop 16).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c17 : ((smallTab0.drop 17).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c18 : ((smallTab0.drop 18).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c19 : ((smallTab0.drop 19).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c20 : ((smallTab0.drop 20).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c21 : ((smallTab0.drop 21).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c22 : ((smallTab0.drop 22).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c23 : ((smallTab0.drop 23).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c24 : ((smallTab0.drop 24).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c25 : ((smallTab0.drop 25).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c26 : ((smallTab0.drop 26).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c27 : ((smallTab0.drop 27).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c28 : ((smallTab0.drop 28).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c29 : ((smallTab0.drop 29).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c30 : ((smallTab0.drop 30).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c31 : ((smallTab0.drop 31).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c32 : ((smallTab0.drop 32).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c33 : ((smallTab0.drop 33).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c34 : ((smallTab0.drop 34).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c35 : ((smallTab0.drop 35).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c36 : ((smallTab0.drop 36).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c37 : ((smallTab0.drop 37).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c38 : ((smallTab0.drop 38).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c39 : ((smallTab0.drop 39).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c40 : ((smallTab0.drop 40).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c41 : ((smallTab0.drop 41).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c42 : ((smallTab0.drop 42).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c43 : ((smallTab0.drop 43).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c44 : ((smallTab0.drop 44).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c45 : ((smallTab0.drop 45).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c46 : ((smallTab0.drop 46).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c47 : ((smallTab0.drop 47).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c48 : ((smallTab0.drop 48).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c49 : ((smallTab0.drop 49).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c50 : ((smallTab0.drop 50).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c51 : ((smallTab0.drop 51).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c52 : ((smallTab0.drop 52).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c53 : ((smallTab0.drop 53).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c54 : ((smallTab0.drop 54).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c55 : ((smallTab0.drop 55).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c56 : ((smallTab0.drop 56).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c57 : ((smallTab0.drop 57).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c58 : ((smallTab0.drop 58).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_c59 : ((smallTab0.drop 59).take 1).all smallOK = true := by decide +kernel

theorem smallTab0_ok : smallTab0.all smallOK = true := by
  have h60 : (smallTab0.drop 60).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h59 := list_all_chunk smallTab0 smallOK 59 1 smallTab0_c59 h60
  have h58 := list_all_chunk smallTab0 smallOK 58 1 smallTab0_c58 h59
  have h57 := list_all_chunk smallTab0 smallOK 57 1 smallTab0_c57 h58
  have h56 := list_all_chunk smallTab0 smallOK 56 1 smallTab0_c56 h57
  have h55 := list_all_chunk smallTab0 smallOK 55 1 smallTab0_c55 h56
  have h54 := list_all_chunk smallTab0 smallOK 54 1 smallTab0_c54 h55
  have h53 := list_all_chunk smallTab0 smallOK 53 1 smallTab0_c53 h54
  have h52 := list_all_chunk smallTab0 smallOK 52 1 smallTab0_c52 h53
  have h51 := list_all_chunk smallTab0 smallOK 51 1 smallTab0_c51 h52
  have h50 := list_all_chunk smallTab0 smallOK 50 1 smallTab0_c50 h51
  have h49 := list_all_chunk smallTab0 smallOK 49 1 smallTab0_c49 h50
  have h48 := list_all_chunk smallTab0 smallOK 48 1 smallTab0_c48 h49
  have h47 := list_all_chunk smallTab0 smallOK 47 1 smallTab0_c47 h48
  have h46 := list_all_chunk smallTab0 smallOK 46 1 smallTab0_c46 h47
  have h45 := list_all_chunk smallTab0 smallOK 45 1 smallTab0_c45 h46
  have h44 := list_all_chunk smallTab0 smallOK 44 1 smallTab0_c44 h45
  have h43 := list_all_chunk smallTab0 smallOK 43 1 smallTab0_c43 h44
  have h42 := list_all_chunk smallTab0 smallOK 42 1 smallTab0_c42 h43
  have h41 := list_all_chunk smallTab0 smallOK 41 1 smallTab0_c41 h42
  have h40 := list_all_chunk smallTab0 smallOK 40 1 smallTab0_c40 h41
  have h39 := list_all_chunk smallTab0 smallOK 39 1 smallTab0_c39 h40
  have h38 := list_all_chunk smallTab0 smallOK 38 1 smallTab0_c38 h39
  have h37 := list_all_chunk smallTab0 smallOK 37 1 smallTab0_c37 h38
  have h36 := list_all_chunk smallTab0 smallOK 36 1 smallTab0_c36 h37
  have h35 := list_all_chunk smallTab0 smallOK 35 1 smallTab0_c35 h36
  have h34 := list_all_chunk smallTab0 smallOK 34 1 smallTab0_c34 h35
  have h33 := list_all_chunk smallTab0 smallOK 33 1 smallTab0_c33 h34
  have h32 := list_all_chunk smallTab0 smallOK 32 1 smallTab0_c32 h33
  have h31 := list_all_chunk smallTab0 smallOK 31 1 smallTab0_c31 h32
  have h30 := list_all_chunk smallTab0 smallOK 30 1 smallTab0_c30 h31
  have h29 := list_all_chunk smallTab0 smallOK 29 1 smallTab0_c29 h30
  have h28 := list_all_chunk smallTab0 smallOK 28 1 smallTab0_c28 h29
  have h27 := list_all_chunk smallTab0 smallOK 27 1 smallTab0_c27 h28
  have h26 := list_all_chunk smallTab0 smallOK 26 1 smallTab0_c26 h27
  have h25 := list_all_chunk smallTab0 smallOK 25 1 smallTab0_c25 h26
  have h24 := list_all_chunk smallTab0 smallOK 24 1 smallTab0_c24 h25
  have h23 := list_all_chunk smallTab0 smallOK 23 1 smallTab0_c23 h24
  have h22 := list_all_chunk smallTab0 smallOK 22 1 smallTab0_c22 h23
  have h21 := list_all_chunk smallTab0 smallOK 21 1 smallTab0_c21 h22
  have h20 := list_all_chunk smallTab0 smallOK 20 1 smallTab0_c20 h21
  have h19 := list_all_chunk smallTab0 smallOK 19 1 smallTab0_c19 h20
  have h18 := list_all_chunk smallTab0 smallOK 18 1 smallTab0_c18 h19
  have h17 := list_all_chunk smallTab0 smallOK 17 1 smallTab0_c17 h18
  have h16 := list_all_chunk smallTab0 smallOK 16 1 smallTab0_c16 h17
  have h15 := list_all_chunk smallTab0 smallOK 15 1 smallTab0_c15 h16
  have h14 := list_all_chunk smallTab0 smallOK 14 1 smallTab0_c14 h15
  have h13 := list_all_chunk smallTab0 smallOK 13 1 smallTab0_c13 h14
  have h12 := list_all_chunk smallTab0 smallOK 12 1 smallTab0_c12 h13
  have h11 := list_all_chunk smallTab0 smallOK 11 1 smallTab0_c11 h12
  have h10 := list_all_chunk smallTab0 smallOK 10 1 smallTab0_c10 h11
  have h9 := list_all_chunk smallTab0 smallOK 9 1 smallTab0_c9 h10
  have h8 := list_all_chunk smallTab0 smallOK 8 1 smallTab0_c8 h9
  have h7 := list_all_chunk smallTab0 smallOK 7 1 smallTab0_c7 h8
  have h6 := list_all_chunk smallTab0 smallOK 6 1 smallTab0_c6 h7
  have h5 := list_all_chunk smallTab0 smallOK 5 1 smallTab0_c5 h6
  have h4 := list_all_chunk smallTab0 smallOK 4 1 smallTab0_c4 h5
  have h3 := list_all_chunk smallTab0 smallOK 3 1 smallTab0_c3 h4
  have h2 := list_all_chunk smallTab0 smallOK 2 1 smallTab0_c2 h3
  have h1 := list_all_chunk smallTab0 smallOK 1 1 smallTab0_c1 h2
  have h0 := list_all_chunk smallTab0 smallOK 0 1 smallTab0_c0 h1
  simpa using h0

end Q281L
